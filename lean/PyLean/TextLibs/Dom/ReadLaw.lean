import PyLean.TextLibs.Dom.WriteLaw

/-! A small reader for what `toxml` writes, and which trees come back -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Dom

open PyLean PyLean.CoreLibs.Cli

/-! ### The reader. It follows XML 1.0: line ends are normalized first (2.11), references are replaced, `--` in a comment and a `<` in an attribute value are errors, an end tag must have the name of its start tag, and an attribute may come only once. It reads no DOCTYPE, only double quotes, only the references that minidom writes, and one space before an attribute. -/
def strip : T → T → Option T
  | [], s => some s
  | _ :: _, [] => none
  | a :: p, c :: s => if a = c then strip p s else none
/-- What is before the first `p`, and what is behind it -/
def upTo (p : T) : T → Option (T × T)
  | [] => none
  | c :: s => match strip p (c :: s) with
    | some r => some ([], r)
    | none => (upTo p s).map fun q => (c :: q.1, q.2)
/-- The characters that end a name -/
def ends (c : Nat) : Bool := [32, 9, 10, 13, 47, 62, 61, 34, 39, 60, 38, 63, 33].contains c
def word (s : T) : T × T := (s.takeWhile fun c => !ends c, s.dropWhile fun c => !ends c)
def lineEnds : T → T
  | 13 :: 10 :: r => 10 :: lineEnds r
  | 13 :: r => 10 :: lineEnds r
  | c :: r => c :: lineEnds r
  | [] => []
def refs : List (T × Nat) := [(cs "&amp;", 38), (cs "&lt;", 60), (cs "&gt;", 62), (cs "&quot;", 34), (cs "&#13;", 13), (cs "&#10;", 10), (cs "&#9;", 9)]
def someRef (s : T) : List (T × Nat) → Option (Nat × T)
  | [] => none
  | (p, c) :: r => match strip p s with | some s => some (c, s) | none => someRef s r
def unesc : Nat → T → Option T
  | _, [] => some []
  | 0, _ :: _ => none
  | n + 1, c :: r => if c = 38 then match someRef (c :: r) refs with | some (d, s) => (unesc n s).map (d :: ·) | none => none
      else (unesc n r).map (c :: ·)
def readAttrs : Nat → T → Option (List (T × T) × T)
  | 0, _ => none
  | n + 1, s => match strip (cs " ") s with
    | none => some ([], s)
    | some s =>
      let (w, s) := word s
      if w = [] then none else
      match strip (cs "=\"") s with
      | none => none
      | some s => match upTo (cs "\"") s with
        | none => none
        | some (v, s) => if 60 ∈ v then none else
          match unesc v.length v, readAttrs n s with
          | some v, some (l, s) => some ((w, v) :: l, s)
          | _, _ => none
def white (c : Nat) : Bool := c == 32 || c == 9 || c == 10
def readMany : Nat → T → Option (Fo × T)
  | 0, _ => none
  | _ + 1, [] => some (.nil, [])
  | n + 1, c :: s0 =>
    let s := c :: s0
    if (strip (cs "</") s).isSome then some (.nil, s) else
    match strip (cs "<!--") s with
    | some s => match upTo (cs "--") s with
      | some (t, s) => match strip (cs ">") s with
        | some s => (readMany n s).map fun q => (.comment t q.1, q.2)
        | none => none
      | none => none
    | none => match strip (cs "<![CDATA[") s with
    | some s => match upTo (cs "]]>") s with
      | some (t, s) => (readMany n s).map fun q => (.cdata t q.1, q.2)
      | none => none
    | none => match strip (cs "<?") s with
    | some s =>
      let (w, s) := word s
      if w = [] then none else
      match upTo (cs "?>") s with
      | some (t, s) => if (t.takeWhile white) = [] ∧ t ≠ [] then none else (readMany n s).map fun q => (.pi w (t.dropWhile white) q.1, q.2)
      | none => none
    | none => match strip (cs "<") s with
    | some s =>
      let (w, s) := word s
      if w = [] then none else
      match readAttrs s.length s with
      | none => none
      | some (l, s) => if ¬ (l.map (·.1)).Nodup then none else
        match strip (cs "/>") s with
        | some s => (readMany n s).map fun q => (.el w l .nil q.1, q.2)
        | none => match strip (cs ">") s with
          | none => none
          | some s => match readMany n s with
            | none => none
            | some (ks, s) => match strip (cs "</" ++ w ++ cs ">") s with
              | none => none
              | some s => (readMany n s).map fun q => (.el w l ks q.1, q.2)
    | none =>
      let t := s.takeWhile fun c => c != 60
      match unesc t.length t, readMany n (s.dropWhile fun c => c != 60) with
      | some t, some q => some (.text t q.1, q.2)
      | _, _ => none
/-- The trees that a text is, if it is well-formed; the number bounds the nesting and the number of nodes. -/
def readXml (n : Nat) (s : T) : Option Fo := match readMany n (lineEnds s) with | some (f, []) => some f | _ => none

/-! ### The trees that come back -/
/-- The mark p that ends the text b is not in b, nor does it begin in b and end in the mark. -/
def Clean (p b : T) : Prop := ∀ a c, b ++ p = a ++ p ++ c → c = []
def Name (n : T) : Prop := n ≠ [] ∧ ∀ c ∈ n, ends c = false
/-- Names are names. An attribute has any value. A Text is not empty, has no CR and no Text behind it. A comment has no `--`, does not end in `-` and has no CR; a CDATA section has no `]]>` and no CR; the data of an instruction have no `?>` and no CR and do not begin with white space. -/
def Fo.fit : Fo → Prop
  | .nil => True
  | .el n l k next => Name n ∧ (∀ p ∈ l, Name p.1) ∧ (l.map (·.1)).Nodup ∧ k.fit ∧ next.fit
  | .text t next => t ≠ [] ∧ 13 ∉ t ∧ (∀ u v, next ≠ .text u v) ∧ next.fit
  | .cdata t next => Clean (cs "]]>") t ∧ 13 ∉ t ∧ next.fit
  | .comment t next => Clean (cs "--") t ∧ 13 ∉ t ∧ next.fit
  | .pi a b next => Name a ∧ Clean (cs "?>") b ∧ (∀ c r, b = c :: r → white c = false) ∧ 13 ∉ b ∧ next.fit
/-- What `toxml` writes for the trees f, by ToXmlLaw -/
def plain (f : Fo) : T := render [] [] [] (lines 0 f)
def BackLaw : Prop := ∀ (f : Fo), f.fit → f.sound ∧ ∃ n0, ∀ n, n0 ≤ n → readXml n (plain f) = some f

theorem strip_app (p s : T) : strip p (p ++ s) = some s := by
  induction p with
  | nil => cases s <;> rfl
  | cons a p ih => simp [strip, ih]
theorem strip_some {p s r : T} (h : strip p s = some r) : s = p ++ r := by
  induction p generalizing s with
  | nil => cases s <;> simp [strip] at h <;> simp [h]
  | cons a p ih =>
    cases s with
    | nil => cases h
    | cons c s =>
      simp only [strip] at h; split at h
      · next e => rw [ih h, e]; rfl
      · cases h
theorem upTo_ok (p b s : T) (hp : p ≠ []) (h : Clean p b) : upTo p (b ++ p ++ s) = some (b, s) := by
  induction b with
  | nil =>
    cases p with
    | nil => exact absurd rfl hp
    | cons a p =>
      have := strip_app (a :: p) s
      simp only [List.nil_append, List.cons_append] at this ⊢
      unfold upTo; rw [this]
  | cons x b ih =>
    have i := ih fun a c e => h (x :: a) c (by simp [e])
    simp only [List.cons_append] at i ⊢
    unfold upTo
    cases hs : strip p (x :: (b ++ p ++ s)) with
    | none => simp only [i]; rfl
    | some r =>
      exfalso
      have e := strip_some hs
      have e' : (x :: b ++ p) ++ s = p ++ r := by simpa using e
      obtain ⟨c, hc⟩ : p <+: x :: b ++ p := by
        apply List.prefix_of_prefix_length_le (l₃ := (x :: b ++ p) ++ s) ⟨r, e'.symm⟩ (List.prefix_append _ _); simp; omega
      have := h [] c (by simpa using hc.symm)
      subst this
      have := congrArg List.length hc; simp at this
      exact Nat.ne_of_lt (Nat.lt_succ_of_le (Nat.le_add_left _ _)) this
theorem word_ok (w s : T) (hw : Name w) (hs : ∃ c r, s = c :: r ∧ ends c = true) : word (w ++ s) = (w, s) := by
  obtain ⟨c, r, rfl, hc⟩ := hs
  unfold word
  have a : ∀ x ∈ w, (!ends x) = true := fun x hx => by rw [hw.2 x hx]; rfl
  rw [List.takeWhile_append_of_pos a, List.dropWhile_append_of_pos a]
  simp [List.takeWhile_cons, List.dropWhile_cons, hc]
theorem lineEnds_id {s : T} (h : 13 ∉ s) : lineEnds s = s := by
  induction s with
  | nil => rfl
  | cons c r ih =>
    simp only [List.mem_cons, not_or] at h
    unfold lineEnds
    split
    · next e => cases e; exact absurd rfl h.1
    · next e => cases e; exact absurd rfl h.1
    · next e => cases e; rw [ih h.2]
    · next e => cases e

theorem one_len (a : Bool) (c : Nat) : 1 ≤ (one a c).length := by unfold one; repeat' split
                                                                  all_goals first | decide | simp
theorem unesc_one (a : Bool) (c n : Nat) (s : T) (h : a = true ∨ True) : unesc (n + 1) (one a c ++ s) = (unesc n s).map (c :: ·) := by
  have key : ∀ (p : T) (d : Nat), (p, d) ∈ refs → ∀ s, unesc (n + 1) (p ++ s) = (unesc n s).map (d :: ·) := by
    intro p d hp s
    simp only [refs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
    have e1 : cs "&amp;" = [38, 97, 109, 112, 59] := by decide
    have e2 : cs "&lt;" = [38, 108, 116, 59] := by decide
    have e3 : cs "&gt;" = [38, 103, 116, 59] := by decide
    have e4 : cs "&quot;" = [38, 113, 117, 111, 116, 59] := by decide
    have e5 : cs "&#13;" = [38, 35, 49, 51, 59] := by decide
    have e6 : cs "&#10;" = [38, 35, 49, 48, 59] := by decide
    have e7 : cs "&#9;" = [38, 35, 57, 59] := by decide
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [e1, e2, e3, e4, e5, e6, e7, unesc, refs, someRef, strip]
  unfold one
  by_cases x1 : c = 38; · rw [if_pos x1]; exact key _ _ (by simp [refs, x1]) s
  by_cases x2 : c = 60; · rw [if_neg x1, if_pos x2]; exact key _ _ (by simp [refs, x2]) s
  by_cases x3 : c = 62; · rw [if_neg x1, if_neg x2, if_pos x3]; exact key _ _ (by simp [refs, x3]) s
  rw [if_neg x1, if_neg x2, if_neg x3]
  split; · next h => exact key _ _ (by simp [refs, h.2]) s
  split; · next h => exact key _ _ (by simp [refs, h.2]) s
  split; · next h => exact key _ _ (by simp [refs, h.2]) s
  split; · next h => exact key _ _ (by simp [refs, h.2]) s
  simp [unesc, x1]
theorem unesc_ok (a : Bool) (t : T) (n : Nat) (h : t.length ≤ n) : unesc n (t.flatMap (one a)) = some t := by
  induction t generalizing n with
  | nil => cases n <;> rfl
  | cons c r ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at h; omega⟩
    rw [List.flatMap_cons, unesc_one a c m _ (.inr trivial), ih m (by simp at h; omega)]; rfl
theorem len_flat (a : Bool) (t : T) : t.length ≤ (t.flatMap (one a)).length := by
  induction t with
  | nil => simp
  | cons c r ih => rw [List.flatMap_cons, List.length_append, List.length_cons]; have := one_len a c; omega
theorem not_in_one (a : Bool) (c x : Nat) (hx : x = 60 ∨ (a = true ∧ (x = 34 ∨ x = 13)) ∨ (x = 13 ∧ c ≠ 13)) : x ∉ one a c := by
  unfold one
  have d : ∀ p ∈ [cs "&amp;", cs "&lt;", cs "&gt;", cs "&quot;", cs "&#13;", cs "&#10;", cs "&#9;"], 60 ∉ p ∧ 34 ∉ p ∧ 13 ∉ p := by decide
  have d' : ∀ p ∈ [cs "&amp;", cs "&lt;", cs "&gt;", cs "&quot;", cs "&#13;", cs "&#10;", cs "&#9;"], x ∉ p := fun p hp => by
    have := d p hp; rcases hx with rfl | ⟨_, rfl | rfl⟩ | ⟨rfl, _⟩
    · exact this.1
    · exact this.2.1
    · exact this.2.2
    · exact this.2.2
  split; · exact d' _ (by simp)
  split; · exact d' _ (by simp)
  split; · exact d' _ (by simp)
  split; · exact d' _ (by simp)
  split; · exact d' _ (by simp)
  split; · exact d' _ (by simp)
  split; · exact d' _ (by simp)
  simp only [List.mem_singleton]
  rcases hx with rfl | ⟨rfl, rfl | rfl⟩ | ⟨rfl, h⟩ <;> simp_all <;> omega

theorem plain_nil : plain .nil = [] := rfl
theorem render0 (a : Option Nat) (t : T) (r : List (Option Nat × T)) (k : Nat) : render [] [] [] ((a, t) :: r) = t ++ render [] [] [] r := by
  have z : ∀ k, times k [] = [] := fun k => by induction k with | zero => rfl | succ n ih => simp [times, ih]
  cases a <;> simp [render, z]
theorem render_k (f : Fo) (k : Nat) : render [] [] [] (lines k f) = plain f := by
  induction k with
  | zero => rfl
  | succ k ih => rw [render_deep, List.append_nil, ih]
theorem plain_text (t : T) (nx : Fo) : plain (.text t nx) = esc t ++ plain nx := render0 _ _ _ 0
theorem plain_cdata (t : T) (nx : Fo) : plain (.cdata t nx) = cs "<![CDATA[" ++ (t ++ cs "]]>" ++ plain nx) := (render0 _ _ _ 0).trans (by simp [quoted, plain])
theorem plain_comment (t : T) (nx : Fo) : plain (.comment t nx) = cs "<!--" ++ (t ++ cs "--" ++ (cs ">" ++ plain nx)) := (render0 _ _ _ 0).trans (by
  have : cs "-->" = cs "--" ++ cs ">" := by decide
  simp [quoted, plain, this])
theorem plain_pi (a b : T) (nx : Fo) : plain (.pi a b nx) = cs "<?" ++ (a ++ (cs " " ++ b ++ cs "?>" ++ plain nx)) := (render0 _ _ _ 0).trans (by simp [quoted, plain])
theorem plain_el (n : T) (l : List (T × T)) (ks nx : Fo) : plain (.el n l ks nx) =
    cs "<" ++ (n ++ (atts l ++ (if ks = .nil then cs "/>" ++ plain nx else cs ">" ++ (plain ks ++ (cs "</" ++ n ++ cs ">" ++ plain nx))))) := by
  have e0 : render [] [] [] [] = [] := rfl
  show render [] [] [] ((if ks = .nil then [(some 0, tag n l "/>")] else match only ks with
      | some c => [(some 0, tag n l ">" ++ c ++ quoted "</" ">" n)]
      | none => (some 0, tag n l ">") :: lines 1 ks ++ [(some 0, quoted "</" ">" n)]) ++ lines 0 nx) = _
  rw [render_append, render_k nx 0]
  split
  · rw [render0 _ _ _ 0, e0]; simp [tag]
  · split
    · next c hc =>
      have : c = plain ks := by
        cases ks with
        | text t n => cases n <;> cases hc; exact ((plain_text _ _).trans (by simp [plain_nil])).symm
        | cdata t n => cases n <;> cases hc; exact ((plain_cdata _ _).trans (by simp [plain_nil, quoted])).symm
        | _ => cases hc
      rw [render0 _ _ _ 0, this, e0]; simp [tag, quoted]
    · rw [List.cons_append, render0 _ _ _ 0, render_append, render_k, render0 _ _ _ 0, e0]; simp [tag, quoted]

theorem cs13 : 13 ∉ cs "<" ∧ 13 ∉ cs "<![CDATA[" ∧ 13 ∉ cs "]]>" ∧ 13 ∉ cs "<!--" ∧ 13 ∉ cs "--" ∧ 13 ∉ cs ">" ∧ 13 ∉ cs "<?" ∧ 13 ∉ cs " " ∧ 13 ∉ cs "?>" ∧ 13 ∉ cs "/>" ∧ 13 ∉ cs "</" ∧ 13 ∉ cs "=\"" ∧ 13 ∉ cs "\"" := by decide
theorem name13 {n : T} (h : Name n) : 13 ∉ n := fun hm => by have := h.2 13 hm; revert this; decide
theorem no13 (f : Fo) (h : f.fit) : 13 ∉ plain f := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩ := cs13
  induction f with
  | nil => simp [plain_nil]
  | el n l ks nx i1 i2 =>
    obtain ⟨h1, h2, _, h3, h4⟩ := h
    have n1 := name13 h1
    have a1 : 13 ∉ atts l := by
      unfold atts; simp only [List.mem_flatMap, not_exists, not_and]; intro p hp
      have := name13 (h2 p hp)
      have v : 13 ∉ p.2.flatMap (one true) := by
        simp only [List.mem_flatMap, not_exists, not_and]; intro c _; exact not_in_one true c 13 (.inr (.inl ⟨rfl, .inr rfl⟩))
      simp only [List.mem_append, not_or]; exact ⟨⟨⟨⟨c8, this⟩, c12⟩, v⟩, c13⟩
    rw [plain_el]
    split <;> simp only [List.mem_append, not_or]
    · exact ⟨c1, n1, a1, c10, i2 h4⟩
    · exact ⟨c1, n1, a1, c6, i1 h3, ⟨⟨c11, n1⟩, c6⟩, i2 h4⟩
  | text t nx ih =>
    rw [plain_text]; simp only [List.mem_append, not_or]
    refine ⟨?_, ih h.2.2.2⟩
    unfold esc; simp only [List.mem_flatMap, not_exists, not_and]; intro c hc
    exact not_in_one false c 13 (.inr (.inr ⟨rfl, by rintro rfl; exact h.2.1 hc⟩))
  | cdata t nx ih => rw [plain_cdata]; simp only [List.mem_append, not_or]; exact ⟨c2, ⟨h.2.1, c3⟩, ih h.2.2⟩
  | comment t nx ih => rw [plain_comment]; simp only [List.mem_append, not_or]; exact ⟨c4, ⟨h.2.1, c5⟩, c6, ih h.2.2⟩
  | pi a b nx ih => rw [plain_pi]; simp only [List.mem_append, not_or]; exact ⟨c7, name13 h.1, ⟨⟨c8, h.2.2.2.1⟩, c9⟩, ih h.2.2.2.2⟩

/-- The attributes come back. -/
theorem attrs_back (l : List (T × T)) (h : ∀ p ∈ l, Name p.1) (s : T) (hs : strip (cs " ") s = none) : ∀ n, l.length < n → readAttrs n (atts l ++ s) = some (l, s) := by
  induction l with
  | nil => intro n hn; obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
           show readAttrs (m + 1) s = _; unfold readAttrs; rw [hs]
  | cons p r ih =>
    intro n hn; obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hp := h p (.head _)
    have E : atts (p :: r) ++ s = cs " " ++ (p.1 ++ (cs "=\"" ++ (p.2.flatMap (one true) ++ cs "\"" ++ (atts r ++ s)))) := by simp [atts]
    have q34 : 34 ∉ p.2.flatMap (one true) := by
      simp only [List.mem_flatMap, not_exists, not_and]; intro c _; exact not_in_one true c 34 (.inr (.inl ⟨rfl, .inl rfl⟩))
    have q60 : 60 ∉ p.2.flatMap (one true) := by
      simp only [List.mem_flatMap, not_exists, not_and]; intro c _; exact not_in_one true c 60 (.inl rfl)
    have cl : Clean (cs "\"") (p.2.flatMap (one true)) := by
      intro a c hc
      have e : cs "\"" = [34] := by decide
      rw [e] at hc
      cases c with
      | nil => rfl
      | cons x c =>
        exfalso
        obtain ⟨c', y, hy⟩ : ∃ c' y, x :: c = c' ++ [y] := ⟨_, _, (List.dropLast_concat_getLast (by simp)).symm⟩
        rw [hy, ← List.append_assoc] at hc
        have := (List.append_inj' hc rfl).1
        rw [this] at q34; simp at q34
    have e61 : cs "=\"" ++ (p.2.flatMap (one true) ++ cs "\"" ++ (atts r ++ s)) = 61 :: 34 :: (p.2.flatMap (one true) ++ cs "\"" ++ (atts r ++ s)) := by
      have : cs "=\"" = [61, 34] := by decide
      rw [this]; rfl
    have w := word_ok p.1 (cs "=\"" ++ (p.2.flatMap (one true) ++ cs "\"" ++ (atts r ++ s))) hp ⟨61, 34 :: (p.2.flatMap (one true) ++ cs "\"" ++ (atts r ++ s)), e61, by decide⟩
    rw [E]; unfold readAttrs
    rw [strip_app]; simp only [w, if_neg hp.1, strip_app]
    rw [upTo_ok _ _ _ (by decide) cl]
    simp only [if_neg q60, unesc_ok true p.2 _ (len_flat true p.2), ih (fun q hq => h q (.tail _ hq)) m (by simp at hn; omega)]

theorem start60 (f : Fo) (h : ∀ u v, f ≠ .text u v) (s : T) (hs : s = [] ∨ ∃ r, s = 60 :: r) : plain f ++ s = [] ∨ ∃ r, plain f ++ s = 60 :: r := by
  have e1 : cs "<" = [60] := by decide
  have e2 : cs "<![CDATA[" = [60, 33, 91, 67, 68, 65, 84, 65, 91] := by decide
  have e3 : cs "<!--" = [60, 33, 45, 45] := by decide
  have e4 : cs "<?" = [60, 63] := by decide
  cases f with
  | nil => simpa [plain_nil] using hs
  | text t n => exact absurd rfl (h t n)
  | el n l k x => right; rw [plain_el, e1]; exact ⟨_, rfl⟩
  | cdata t n => right; rw [plain_cdata, e2]; exact ⟨_, rfl⟩
  | comment t n => right; rw [plain_comment, e3]; exact ⟨_, rfl⟩
  | pi a b n => right; rw [plain_pi, e4]; exact ⟨_, rfl⟩

theorem back (f : Fo) (h : f.fit) : ∃ n0, ∀ n, n0 ≤ n → ∀ s, (s = [] ∨ ∃ r, s = cs "</" ++ r) → readMany n (plain f ++ s) = some (f, s) := by
  have e1 : cs "<" = [60] := by decide
  have e2 : cs "<![CDATA[" = [60, 33, 91, 67, 68, 65, 84, 65, 91] := by decide
  have e3 : cs "<!--" = [60, 33, 45, 45] := by decide
  have e4 : cs "<?" = [60, 63] := by decide
  have e5 : cs "</" = [60, 47] := by decide
  have e6 : cs "/>" = [47, 62] := by decide
  have e7 : cs ">" = [62] := by decide
  have e8 : cs " " = [32] := by decide
  have e9 : cs "?>" = [63, 62] := by decide
  induction f with
  | nil =>
    refine ⟨1, fun n hn s hs => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [plain_nil, List.nil_append]
    rcases hs with rfl | ⟨r, rfl⟩
    · rfl
    · rw [e5]; simp only [List.cons_append, List.nil_append]; unfold readMany; simp [e5, strip]
  | comment t nx ih =>
    obtain ⟨n0, i⟩ := ih h.2.2
    refine ⟨n0 + 1, fun n hn s hs => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have E : plain (.comment t nx) ++ s = 60 :: 33 :: 45 :: 45 :: (t ++ cs "--" ++ (cs ">" ++ (plain nx ++ s))) := by rw [plain_comment, e3]; simp
    rw [E]; unfold readMany
    have s1 : strip (cs "<!--") (60 :: 33 :: 45 :: 45 :: (t ++ cs "--" ++ (cs ">" ++ (plain nx ++ s)))) = some (t ++ cs "--" ++ (cs ">" ++ (plain nx ++ s))) := by rw [e3]; simp [strip]
    have s0 : strip (cs "</") (60 :: 33 :: 45 :: 45 :: (t ++ cs "--" ++ (cs ">" ++ (plain nx ++ s)))) = none := by rw [e5]; simp [strip]
    simp only [s0, s1, Option.isSome_none, Bool.false_eq_true, if_false, upTo_ok _ _ _ (by decide : cs "--" ≠ []) h.1, strip_app, i m (by omega) s hs]; rfl
  | cdata t nx ih =>
    obtain ⟨n0, i⟩ := ih h.2.2
    refine ⟨n0 + 1, fun n hn s hs => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have E : plain (.cdata t nx) ++ s = 60 :: 33 :: 91 :: 67 :: 68 :: 65 :: 84 :: 65 :: 91 :: (t ++ cs "]]>" ++ (plain nx ++ s)) := by rw [plain_cdata, e2]; simp
    rw [E]; unfold readMany
    have s1 : strip (cs "<![CDATA[") (60 :: 33 :: 91 :: 67 :: 68 :: 65 :: 84 :: 65 :: 91 :: (t ++ cs "]]>" ++ (plain nx ++ s))) = some (t ++ cs "]]>" ++ (plain nx ++ s)) := by rw [e2]; simp [strip]
    have s0 : strip (cs "</") (60 :: 33 :: 91 :: 67 :: 68 :: 65 :: 84 :: 65 :: 91 :: (t ++ cs "]]>" ++ (plain nx ++ s))) = none := by rw [e5]; simp [strip]
    have s2 : strip (cs "<!--") (60 :: 33 :: 91 :: 67 :: 68 :: 65 :: 84 :: 65 :: 91 :: (t ++ cs "]]>" ++ (plain nx ++ s))) = none := by rw [e3]; simp [strip]
    simp only [s0, s1, s2, Option.isSome_none, Bool.false_eq_true, if_false, upTo_ok _ _ _ (by decide : cs "]]>" ≠ []) h.1, i m (by omega) s hs]; rfl
  | pi a b nx ih =>
    obtain ⟨h1, h2, h3, _, h5⟩ := h
    obtain ⟨n0, i⟩ := ih h5
    refine ⟨n0 + 1, fun n hn s hs => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have E : plain (.pi a b nx) ++ s = 60 :: 63 :: (a ++ (32 :: b ++ cs "?>" ++ (plain nx ++ s))) := by rw [plain_pi, e4, e8]; simp
    rw [E]; unfold readMany
    have s1 : strip (cs "<?") (60 :: 63 :: (a ++ (32 :: b ++ cs "?>" ++ (plain nx ++ s)))) = some (a ++ (32 :: b ++ cs "?>" ++ (plain nx ++ s))) := by rw [e4]; simp [strip]
    have s0 : strip (cs "</") (60 :: 63 :: (a ++ (32 :: b ++ cs "?>" ++ (plain nx ++ s)))) = none := by rw [e5]; simp [strip]
    have s2 : strip (cs "<!--") (60 :: 63 :: (a ++ (32 :: b ++ cs "?>" ++ (plain nx ++ s)))) = none := by rw [e3]; simp [strip]
    have s3 : strip (cs "<![CDATA[") (60 :: 63 :: (a ++ (32 :: b ++ cs "?>" ++ (plain nx ++ s)))) = none := by rw [e2]; simp [strip]
    have w := word_ok a (32 :: b ++ cs "?>" ++ (plain nx ++ s)) h1 ⟨32, _, rfl, by decide⟩
    have cl : Clean (cs "?>") (32 :: b) := by
      intro p c hc
      cases p with
      | nil => rw [e9] at hc; simp at hc
      | cons x p => simp only [List.cons_append, List.cons.injEq] at hc; exact h2 p c hc.2
    have tw : (32 :: b).takeWhile white ≠ [] := by simp [List.takeWhile_cons, white]
    have dw : (32 :: b).dropWhile white = b := by
      rw [List.dropWhile_cons]; simp only [white, beq_self_eq_true, Bool.true_or, if_true]
      cases b with
      | nil => rfl
      | cons c r => rw [List.dropWhile_cons, if_neg (by rw [h3 c r rfl]; simp)]
    simp only [s0, s1, s2, s3, w, if_neg h1.1, Option.isSome_none, Bool.false_eq_true, if_false, upTo_ok _ _ _ (by decide : cs "?>" ≠ []) cl, if_neg (fun hh : _ ∧ _ => tw hh.1), dw, i m (by omega) s hs]; rfl
  | text t nx ih =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨n0, i⟩ := ih h4
    refine ⟨n0 + 1, fun n hn s hs => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have n60 : 60 ∉ esc t := by unfold esc; simp only [List.mem_flatMap, not_exists, not_and]; intro c _; exact not_in_one false c 60 (.inl rfl)
    have ne : esc t ≠ [] := fun hh => by
      have := len_flat false t; unfold esc at hh; rw [hh] at this
      exact h1 (List.length_eq_zero_iff.1 (Nat.le_zero.1 this))
    have st := start60 nx h3 s (by rcases hs with rfl | ⟨r, rfl⟩; exact .inl rfl; exact .inr ⟨47 :: r, by rw [e5]; rfl⟩)
    have p1 : ∀ x ∈ esc t, (x != 60) = true := fun x hx => by simp; rintro rfl; exact n60 hx
    have tk : (esc t ++ (plain nx ++ s)).takeWhile (fun c => c != 60) = esc t := by
      rw [List.takeWhile_append_of_pos p1]; rcases st with st | ⟨r, st⟩ <;> rw [st] <;> simp
    have dk : (esc t ++ (plain nx ++ s)).dropWhile (fun c => c != 60) = plain nx ++ s := by
      rw [List.dropWhile_append_of_pos p1]; rcases st with st | ⟨r, st⟩ <;> rw [st] <;> simp
    rw [plain_text, List.append_assoc]
    cases he : esc t with
    | nil => exact absurd he ne
    | cons c r =>
      have c60 : c ≠ 60 := fun hh => n60 (by rw [he, hh]; simp)
      rw [he] at tk dk
      have sn : ∀ p, strip (60 :: p) (c :: (r ++ (plain nx ++ s))) = none := fun p => by simp [strip, Ne.symm c60]
      simp only [List.cons_append] at tk dk ⊢
      unfold readMany
      simp only [e1, e2, e3, e4, e5, sn, Option.isSome_none, Bool.false_eq_true, if_false, tk, dk, i m (by omega) s hs]
      rw [← he, show unesc (esc t).length (esc t) = some t from unesc_ok false t _ (len_flat false t)]
  | el n l ks nx i1 i2 =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    obtain ⟨n1, j1⟩ := i1 h4
    obtain ⟨n2, j2⟩ := i2 h5
    refine ⟨max n1 n2 + 1, fun n' hn s hs => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n' = m + 1 := ⟨n' - 1, by omega⟩
    let R := (if ks = .nil then cs "/>" ++ (plain nx ++ s) else cs ">" ++ (plain ks ++ (cs "</" ++ n ++ cs ">" ++ (plain nx ++ s))))
    have E : plain (.el n l ks nx) ++ s = 60 :: (n ++ (atts l ++ R)) := by
      rw [plain_el, e1]; simp only [R]; split <;> simp
    obtain ⟨c, r, hc⟩ : ∃ c r, n = c :: r := by cases n with | nil => exact absurd rfl h1.1 | cons c r => exact ⟨c, r, rfl⟩
    have cn : ends c = false := h1.2 c (by rw [hc]; simp)
    have c47 : c ≠ 47 := by rintro rfl; revert cn; decide
    have c33 : c ≠ 33 := by rintro rfl; revert cn; decide
    have c63 : c ≠ 63 := by rintro rfl; revert cn; decide
    have s0 : strip (cs "</") (60 :: (n ++ (atts l ++ R))) = none := by rw [e5, hc]; simp [strip, Ne.symm c47]
    have s2 : strip (cs "<!--") (60 :: (n ++ (atts l ++ R))) = none := by rw [e3, hc]; simp [strip, Ne.symm c33]
    have s3 : strip (cs "<![CDATA[") (60 :: (n ++ (atts l ++ R))) = none := by rw [e2, hc]; simp [strip, Ne.symm c33]
    have s4 : strip (cs "<?") (60 :: (n ++ (atts l ++ R))) = none := by rw [e4, hc]; simp [strip, Ne.symm c63]
    have s1 : strip (cs "<") (60 :: (n ++ (atts l ++ R))) = some (n ++ (atts l ++ R)) := by rw [e1]; simp [strip]
    have Rh : strip (cs " ") R = none ∧ ∃ c r, R = c :: r ∧ ends c = true := by
      simp only [R]; split
      · rw [e6, e8]; exact ⟨by simp [strip], 47, _, rfl, by decide⟩
      · rw [e7, e8]; exact ⟨by simp [strip], 62, _, rfl, by decide⟩
    have w := word_ok n (atts l ++ R) h1 (by
      cases l with
      | nil => exact Rh.2
      | cons p q => exact ⟨32, p.1 ++ cs "=\"" ++ p.2.flatMap (one true) ++ cs "\"" ++ (atts q ++ R), by unfold atts; rw [List.flatMap_cons, e8]; simp, by decide⟩)
    have la : l.length < (atts l ++ R).length := by
      have : l.length ≤ (atts l).length := by
        clear w s0 s1 s2 s3 s4 E h2 h3
        induction l with
        | nil => simp
        | cons p q ih => have : atts (p :: q) = cs " " ++ (p.1 ++ cs "=\"" ++ p.2.flatMap (one true) ++ cs "\"" ++ atts q) := by simp [atts]
                         rw [this, e8]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
      obtain ⟨_, c, r, hR, _⟩ := Rh
      rw [List.length_append, hR, List.length_cons]; omega
    have A := attrs_back l h2 R Rh.1 _ la
    rw [E]; unfold readMany
    simp only [s0, s1, s2, s3, s4, w, if_neg h1.1, Option.isSome_none, Bool.false_eq_true, if_false, A, h3, not_true_eq_false]
    simp only [R]
    by_cases hk : ks = .nil
    · subst hk
      simp only [if_true, strip_app, j2 m (by omega) s hs]; rfl
    · rw [if_neg hk]
      have t1 : strip (cs "/>") (cs ">" ++ (plain ks ++ (cs "</" ++ n ++ cs ">" ++ (plain nx ++ s)))) = none := by rw [e6, e7]; simp [strip]
      have J := j1 m (by omega) (cs "</" ++ n ++ cs ">" ++ (plain nx ++ s)) (.inr ⟨n ++ cs ">" ++ (plain nx ++ s), by simp⟩)
      simp only [t1, strip_app, J, j2 m (by omega) s hs]; rfl

theorem clean_pair {t : T} (h : Clean (cs "--") t) : hasPair 45 45 t = false := by
  cases hp : hasPair 45 45 t with
  | false => rfl
  | true =>
    obtain ⟨p, q, e⟩ := (pair_iff 45 45 t).1 hp
    have e' : cs "--" = [45, 45] := by decide
    have := h p (q ++ cs "--") (by rw [e, e']; simp)
    rw [e'] at this; simp at this
theorem clean_cd {t : T} (h : Clean (cs "]]>") t) : hasCdEnd t = false := by
  cases hp : hasCdEnd t with
  | false => rfl
  | true =>
    obtain ⟨p, q, e⟩ := (cd_iff t).1 hp
    have := h p (q ++ cs "]]>") (by rw [e]; simp)
    have e' : cs "]]>" = [93, 93, 62] := by decide
    rw [e'] at this; simp at this
theorem fit_sound (f : Fo) (h : f.fit) : f.sound := by
  induction f with
  | nil => trivial
  | el n l k x i1 i2 => exact ⟨i1 h.2.2.2.1, i2 h.2.2.2.2⟩
  | text t n ih => exact ih h.2.2.2
  | cdata t n ih => exact ⟨clean_cd h.1, ih h.2.2⟩
  | comment t n ih => exact ⟨clean_pair h.1, ih h.2.2⟩
  | pi a b n ih => exact ih h.2.2.2.2
theorem backLaw_proven : BackLaw := by
  intro f h
  refine ⟨fit_sound f h, ?_⟩
  obtain ⟨n0, i⟩ := back f h
  refine ⟨n0, fun n hn => ?_⟩
  have := i n hn [] (.inl rfl)
  unfold readXml
  rw [lineEnds_id (no13 f h)]
  rw [List.append_nil] at this; rw [this]
end PyLean.TextLibs.Dom
