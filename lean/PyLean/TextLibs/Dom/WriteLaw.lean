import PyLean.TextLibs.Dom.Write

/-! What `writexml`, `toxml` and `toprettyxml` write -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Dom

open PyLean PyLean.CoreLibs.Cli

/-! ### `_write_data` -/
/-- A character as `_write_data` writes it: three are escaped in a Text, four more in an attribute value. -/
def one (attr : Bool) (c : Nat) : T :=
  if c = 38 then cs "&amp;" else if c = 60 then cs "&lt;" else if c = 62 then cs "&gt;" else
  if attr = true ∧ c = 34 then cs "&quot;" else if attr = true ∧ c = 13 then cs "&#13;" else if attr = true ∧ c = 10 then cs "&#10;" else if attr = true ∧ c = 9 then cs "&#9;" else [c]
/-- Every character is written by itself: nothing is escaped twice. -/
def EscLaw : Prop := ∀ (t : T) (attr : Bool), escData t attr = t.flatMap (one attr)

theorem repl_if (c : Nat) (b t : T) : (if c ∈ t then repl c b t else t) = repl c b t := by
  split
  · rfl
  · next h =>
    unfold repl
    induction t with
    | nil => rfl
    | cons x r ih =>
      simp only [List.mem_cons, not_or] at h
      rw [List.flatMap_cons, if_neg (Ne.symm h.1), ← ih h.2]; rfl
theorem repl_flat (c : Nat) (b t : T) (f : Nat → T) : repl c b (t.flatMap f) = t.flatMap fun x => repl c b (f x) := by
  unfold repl; rw [List.flatMap_assoc]
theorem repl_one (c x : Nat) (b : T) : repl c b [x] = if x = c then b else [x] := by simp [repl]
theorem escLaw_proven : EscLaw := by
  intro t attr
  unfold escData
  split
  · next h => subst h; rfl
  · simp only [repl_if]
    have h0 : t = t.flatMap fun x => [x] := by simp
    cases attr
    · simp only [Bool.false_eq_true, if_false]
      conv => lhs; rw [h0]
      simp only [repl_flat]
      congr 1; funext x
      simp only [repl_one, one]
      by_cases x1 : x = 38
      · subst x1; decide
      · by_cases x2 : x = 60
        · subst x2; decide
        · simp [x1, x2, repl_one]
    · simp only [if_true]
      conv => lhs; rw [h0]
      simp only [repl_flat]
      congr 1; funext x
      simp only [repl_one, one]
      by_cases x1 : x = 38; · subst x1; decide
      by_cases x2 : x = 60; · subst x2; decide
      by_cases x3 : x = 62; · subst x3; decide
      by_cases x4 : x = 34; · subst x4; decide
      by_cases x5 : x = 13; · subst x5; decide
      by_cases x6 : x = 10; · subst x6; decide
      simp [x1, x2, x3, x4, x5, x6, repl_one]

/-! ### Trees -/
/-- A list of trees: a first node, with its children if it is an element, and those after it -/
inductive Fo
  | nil
  | el (name : T) (attrs : List (T × T)) (kids next : Fo)
  | text (t : T) (next : Fo)
  | cdata (t : T) (next : Fo)
  | comment (t : T) (next : Fo)
  | pi (target data : T) (next : Fo)
  deriving DecidableEq, Repr
/-- The nodes `l` of the heap are the trees `f`. An element has the attributes that `_attrs` has, with the keys of that dict as their names. -/
inductive Rep (h : H) : List Nat → Fo → Prop
  | nil : Rep h [] .nil
  | el (c : Nat) (r : List Nat) (ks next : Fo) : (h.nd c).ty = 1 → Rep h (h.nd c).kids ks → Rep h r next →
      Rep h (c :: r) (.el (h.nd c).name ((attrsOf h c).map fun p => (p.1, (h.nd p.2).data)) ks next)
  | text (c : Nat) (r : List Nat) (next : Fo) : (h.nd c).ty = 3 → Rep h r next → Rep h (c :: r) (.text (h.nd c).data next)
  | cdata (c : Nat) (r : List Nat) (next : Fo) : (h.nd c).ty = 4 → Rep h r next → Rep h (c :: r) (.cdata (h.nd c).data next)
  | comment (c : Nat) (r : List Nat) (next : Fo) : (h.nd c).ty = 8 → Rep h r next → Rep h (c :: r) (.comment (h.nd c).data next)
  | pi (c : Nat) (r : List Nat) (next : Fo) : (h.nd c).ty = 7 → Rep h r next → Rep h (c :: r) (.pi (h.nd c).name (h.nd c).data next)

/-- No comment with `--` and no CDATA section with `]]>`: for those there is a ValueError. -/
def Fo.sound : Fo → Prop
  | .nil => True
  | .el _ _ k n => k.sound ∧ n.sound
  | .text _ n => n.sound
  | .cdata t n => hasCdEnd t = false ∧ n.sound
  | .comment t n => hasPair 45 45 t = false ∧ n.sound
  | .pi _ _ n => n.sound

def esc (t : T) : T := t.flatMap (one false)
def atts (l : List (T × T)) : T := l.flatMap fun p => cs " " ++ p.1 ++ cs "=\"" ++ p.2.flatMap (one true) ++ cs "\""
def tag (n : T) (l : List (T × T)) (fin : String) : T := cs "<" ++ n ++ atts l ++ cs fin
/-- The content of an element whose only child is a Text or a CDATA section -/
def only : Fo → Option T
  | .text t .nil => some (esc t)
  | .cdata t .nil => some (quoted "<![CDATA[" "]]>" t)
  | _ => none
/-- The lines of a text, each with its depth. Every node begins a line, but a CDATA section, which is written without indentation and line end (`none`); an element is one line if it has no children or just one Text or CDATA section, and else its children are lines one step deeper between its two tags. -/
def lines : Nat → Fo → List (Option Nat × T)
  | _, .nil => []
  | k, .el n l ks next =>
    (if ks = .nil then [(some k, tag n l "/>")] else match only ks with
      | some c => [(some k, tag n l ">" ++ c ++ quoted "</" ">" n)]
      | none => (some k, tag n l ">") :: lines (k + 1) ks ++ [(some k, quoted "</" ">" n)]) ++ lines k next
  | k, .text t next => (some k, esc t) :: lines k next
  | k, .cdata t next => (none, quoted "<![CDATA[" "]]>" t) :: lines k next
  | k, .comment t next => (some k, quoted "<!--" "-->" t) :: lines k next
  | k, .pi a b next => (some k, quoted "<?" "?>" (a ++ cs " " ++ b)) :: lines k next
def times : Nat → T → T
  | 0, _ => []
  | n + 1, t => t ++ times n t
def render (ind add nl : T) (l : List (Option Nat × T)) : T := l.flatMap fun
  | (some k, t) => ind ++ times k add ++ t ++ nl
  | (none, t) => t

/-- No node differs but for the two dicts of an element that had none: they are made. -/
def Ens (h h' : H) : Prop := h'.top = h.top ∧ ∀ x, h'.nd x = h.nd x ∨ ((h.nd x).attrs = none ∧ h'.nd x = { h.nd x with attrs := some [], attrsNS := some [] })
theorem Ens.refl (h : H) : Ens h h := ⟨rfl, fun _ => .inl rfl⟩
theorem Ens.trans {a b c : H} (h1 : Ens a b) (h2 : Ens b c) : Ens a c := by
  refine ⟨h2.1.trans h1.1, fun x => ?_⟩
  rcases h1.2 x with p | ⟨p1, p2⟩ <;> rcases h2.2 x with q | ⟨q1, q2⟩
  · exact .inl (q.trans p)
  · right; rw [← p]; exact ⟨q1, q2⟩
  · right; exact ⟨p1, q.trans p2⟩
  · rw [p2] at q1; cases q1
theorem ens_ensure (e : Nat) (h : H) : Ens h (ensure e h) := by
  unfold ensure
  split
  · next h0 =>
    refine ⟨rfl, fun x => ?_⟩
    by_cases hx : x = e
    · subst hx; right; exact ⟨h0, by simp [sAttrs, sAttrsNS, upd_nd]⟩
    · left; simp [sAttrs, sAttrsNS, upd_nd, hx]
  · exact .refl h
theorem Ens.same {h h' : H} (e : Ens h h') (x : Nat) : (h'.nd x).ty = (h.nd x).ty ∧ (h'.nd x).name = (h.nd x).name ∧ (h'.nd x).data = (h.nd x).data ∧ (h'.nd x).kids = (h.nd x).kids ∧ attrsOf h' x = attrsOf h x ∧ (h'.nd x).pub = (h.nd x).pub := by
  unfold attrsOf
  rcases e.2 x with p | ⟨p1, p2⟩
  · rw [p]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [p2, p1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem putAttrs_eq (h : H) (l : List (T × Nat)) (t : T) : putAttrs h l t = t ++ atts (l.map fun p => (p.1, (h.nd p.2).data)) := by
  induction l generalizing t with
  | nil => simp [putAttrs, atts]
  | cons p r ih =>
    obtain ⟨k, a⟩ := p
    unfold putAttrs; rw [ih]
    simp only [List.map_cons, atts, List.flatMap_cons, escLaw_proven _ _, List.append_assoc]

theorem render_append (ind add nl : T) (a b : List (Option Nat × T)) : render ind add nl (a ++ b) = render ind add nl a ++ render ind add nl b := by simp [render]
theorem render_deep (ind add nl : T) (f : Fo) (k : Nat) : render ind add nl (lines (k + 1) f) = render (ind ++ add) add nl (lines k f) := by
  induction f generalizing k with
  | nil => rfl
  | el n l ks next i1 i2 =>
    unfold lines
    rw [render_append, render_append, i2]
    congr 1
    split
    · simp [render, times]
    · split
      · simp [render, times]
      · have : ∀ a b (c : List (Option Nat × T)), a :: c ++ [b] = [a] ++ c ++ [b] := fun _ _ _ => rfl
        rw [this, this, render_append, render_append, render_append, render_append, i1]
        simp [render, times]
  | text t next ih => unfold lines; have : ∀ (a : Option Nat × T) c, a :: c = [a] ++ c := fun _ _ => rfl
                      rw [this, this (some k, _), render_append, render_append, ih]; simp [render, times]
  | cdata t next ih => unfold lines; have : ∀ (a : Option Nat × T) c, a :: c = [a] ++ c := fun _ _ => rfl
                       rw [this, this (none, _) (lines k next), render_append, render_append, ih]; simp [render, times]
  | comment t next ih => unfold lines; have : ∀ (a : Option Nat × T) c, a :: c = [a] ++ c := fun _ _ => rfl
                         rw [this, this (some k, _), render_append, render_append, ih]; simp [render, times]
  | pi a b next ih => unfold lines; have : ∀ (a : Option Nat × T) c, a :: c = [a] ++ c := fun _ _ => rfl
                      rw [this, this (some k, _), render_append, render_append, ih]; simp [render, times]

/-- A text that `_write_data` writes as it is -/
def Blank (t : T) : Prop := ∀ c ∈ t, c ≠ 38 ∧ c ≠ 60 ∧ c ≠ 62
theorem blank_esc {t : T} (h : Blank t) : esc t = t := by
  unfold esc
  induction t with
  | nil => rfl
  | cons x r ih =>
    rw [List.flatMap_cons, ih fun c hc => h c (.tail _ hc)]
    have := h x (.head _)
    simp [one, this.1, this.2.1, this.2.2]
theorem esc_mid {a b t : T} (ha : Blank a) (hb : Blank b) : escData (a ++ t ++ b) false = a ++ esc t ++ b := by
  rw [escLaw_proven]
  have : ∀ s : T, s.flatMap (one false) = esc s := fun _ => rfl
  rw [this]; unfold esc; rw [List.flatMap_append, List.flatMap_append]
  have h1 := blank_esc ha; have h2 := blank_esc hb
  unfold esc at h1 h2; rw [h1, h2]

/-- The children of a Document, or one node: what `writexml` adds to the writer, for the texts `ind`, `add` and `nl` without `&`, `<` and `>` -/
def WriteLaw : Prop := ∀ (h : H) (l : List Nat) (f : Fo), Rep h l f → f.sound → ∃ n0, ∀ n, n0 ≤ n → ∀ ind add nl t, Blank ind → Blank add → Blank nl →
  ∃ h', Ens h h' ∧ eachW (fun c w => writexml n c ind add nl w) l (t, h) = (.ok (), (t ++ render ind add nl (lines 0 f), h'))

theorem rep_shape {h : H} {l : List Nat} {f : Fo} (r : Rep h l f) : (f = .nil → l = []) ∧ (∀ x, only f = some x → ∃ k, l = [k] ∧ (((h.nd k).ty = 3 ∧ x = esc (h.nd k).data) ∨ ((h.nd k).ty = 4 ∧ x = quoted "<![CDATA[" "]]>" (h.nd k).data ∧ f = .cdata (h.nd k).data .nil))) ∧
    (f ≠ .nil → only f = none → ∃ k r, l = k :: r ∧ ¬(r = [] ∧ isText (h.nd k).ty = true)) := by
  cases r with
  | nil => exact ⟨fun _ => rfl, (fun x hx => by cases hx), fun h => absurd rfl h⟩
  | el c r ks nx hc r1 r2 => exact ⟨(fun h => by cases h), (fun x hx => by cases hx), fun _ _ => ⟨c, r, rfl, by rw [hc]; simp [isText]⟩⟩
  | comment c r nx hc r2 => exact ⟨(fun h => by cases h), (fun x hx => by cases hx), fun _ _ => ⟨c, r, rfl, by rw [hc]; simp [isText]⟩⟩
  | pi c r nx hc r2 => exact ⟨(fun h => by cases h), (fun x hx => by cases hx), fun _ _ => ⟨c, r, rfl, by rw [hc]; simp [isText]⟩⟩
  | text c r nx hc r2 =>
    refine ⟨(fun h => by cases h), fun x hx => ?_, fun _ ho => ⟨c, r, rfl, fun hh => ?_⟩⟩
    · cases r2 <;> cases hx
      exact ⟨c, rfl, .inl ⟨hc, rfl⟩⟩
    · obtain ⟨rfl, _⟩ := hh; cases r2; cases ho
  | cdata c r nx hc r2 =>
    refine ⟨(fun h => by cases h), fun x hx => ?_, fun _ ho => ⟨c, r, rfl, fun hh => ?_⟩⟩
    · cases r2 <;> cases hx
      exact ⟨c, rfl, .inr ⟨hc, rfl, rfl⟩⟩
    · obtain ⟨rfl, _⟩ := hh; cases r2; cases ho

theorem eachW_cons (f : Nat → W → Wr) (c : Nat) (r : List Nat) (w : W) : eachW f (c :: r) w = wbnd (f c w) (eachW f r) := rfl
theorem wbnd_ok (w : W) (f : W → Wr) : wbnd (.ok (), w) f = f w := rfl

theorem write_ens {h : H} {l : List Nat} {f : Fo} (r : Rep h l f) (s : f.sound) : ∃ n0, ∀ n, n0 ≤ n → ∀ ind add nl t g, Blank ind → Blank add → Blank nl → Ens h g →
    ∃ h', Ens g h' ∧ eachW (fun c w => writexml n c ind add nl w) l (t, g) = (.ok (), (t ++ render ind add nl (lines 0 f), h')) := by
  have go : ∀ (c : Nat) (r : List Nat) (next : Fo) (x : List (Option Nat × T)) (n2 : Nat),
      (∀ n, n2 ≤ n → ∀ ind add nl t g, Blank ind → Blank add → Blank nl → Ens h g → ∃ h', Ens g h' ∧ eachW (fun c w => writexml n c ind add nl w) r (t, g) = (.ok (), (t ++ render ind add nl (lines 0 next), h'))) →
      ∀ n1, (∀ m, n1 ≤ m → ∀ ind add nl t g, Blank ind → Blank add → Blank nl → Ens h g → ∃ h', Ens g h' ∧ writexml (m + 1) c ind add nl (t, g) = (.ok (), (t ++ render ind add nl x, h'))) →
      ∃ n0, ∀ n, n0 ≤ n → ∀ ind add nl t g, Blank ind → Blank add → Blank nl → Ens h g →
        ∃ h', Ens g h' ∧ eachW (fun c w => writexml n c ind add nl w) (c :: r) (t, g) = (.ok (), (t ++ render ind add nl (x ++ lines 0 next), h')) := by
    intro c r next x n2 i2 n1 i1
    refine ⟨max (n1 + 1) n2, fun n hn ind add nl t g b1 b2 b3 hg => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨g1, E1, q1⟩ := i1 m (by omega) ind add nl t g b1 b2 b3 hg
    obtain ⟨g2, E2, q2⟩ := i2 (m + 1) (by omega) ind add nl (t ++ render ind add nl x) g1 b1 b2 b3 (hg.trans E1)
    refine ⟨g2, E1.trans E2, ?_⟩
    rw [eachW_cons, q1, wbnd_ok, q2, render_append, List.append_assoc]
  induction r with
  | nil => exact ⟨0, fun n _ ind add nl t g _ _ _ _ => ⟨g, .refl g, by simp [eachW, render, lines]⟩⟩
  | el c r ks next hc r1 r2 i1 i2 =>
    obtain ⟨n1, j1⟩ := i1 s.1
    obtain ⟨n2, j2⟩ := i2 s.2
    obtain ⟨s1, s2, s3⟩ := rep_shape r1
    refine go c r next _ n2 j2 (n1 + 1) fun m hm ind add nl t g b1 b2 b3 hg => ?_
    have E := hg.trans (ens_ensure c g)
    obtain ⟨e1, e2, e3, e4, e5, _⟩ := hg.same c
    obtain ⟨f1, f2, f3, f4, f5, _⟩ := E.same c
    have at0 : ∀ q, putAttrs (ensure c g) (attrsOf (ensure c g) c) q = q ++ atts ((attrsOf h c).map fun p => (p.1, (h.nd p.2).data)) := fun q => by
      rw [putAttrs_eq, f5, List.map_congr_left (fun p _ => by rw [(E.same p.2).2.2.1])]
    unfold writexml
    simp only [e1, hc, e2, e4, put, at0]
    by_cases k0 : ks = .nil
    · rw [s1 k0, if_pos k0]
      exact ⟨ensure c g, ens_ensure c g, by simp [render, times, tag, List.append_assoc]⟩
    · rw [if_neg k0]
      cases ho : only ks with
      | some x =>
        obtain ⟨k, hk, hx⟩ := s2 x ho
        obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
        have tk := E.same k
        refine ⟨ensure c g, ens_ensure c g, ?_⟩
        rcases hx with ⟨h3, rfl⟩ | ⟨h4, rfl, fc⟩
        · simp [hk, writexml, tk.1, h3, isText, wbnd, put, tk.2.2.1, render, times, tag, List.append_assoc, escLaw_proven _ _, esc]
        · have hs : hasCdEnd (h.nd k).data = false := by have := s.1; rw [fc] at this; exact this.1
          simp [hk, writexml, tk.1, h4, isText, wbnd, put, tk.2.2.1, render, times, tag, List.append_assoc, hs]
      | none =>
        obtain ⟨k, r', hk, hx⟩ := s3 k0 ho
        have tk := E.same k
        obtain ⟨g1, E1, q1⟩ := j1 m (by omega) (ind ++ add) add nl (t ++ (ind ++ cs "<" ++ (h.nd c).name) ++ atts ((attrsOf h c).map fun p => (p.1, (h.nd p.2).data)) ++ cs ">" ++ nl) (ensure c g)
          (fun x hx => by rcases List.mem_append.1 hx with hx | hx; exact b1 x hx; exact b2 x hx) b2 b3 E
        rw [hk] at q1
        refine ⟨g1, (ens_ensure c g).trans E1, ?_⟩
        simp only [hk]
        rw [if_neg (by simp only [tk.1]; exact hx), q1, wbnd_ok]
        have : ∀ a b (c : List (Option Nat × T)), a :: c ++ [b] = [a] ++ c ++ [b] := fun _ _ _ => rfl
        simp only [wbnd_ok]
        rw [this, render_append, render_append, render_deep]
        simp [render, times, tag, List.append_assoc]
  | text c r next hc r2 i2 =>
    obtain ⟨n2, j2⟩ := i2 s
    refine go c r next [(some 0, esc (h.nd c).data)] n2 j2 0 fun m _ ind add nl t g b1 b2 b3 hg => ⟨g, .refl g, ?_⟩
    have := hg.same c
    simp only [writexml, this.1, hc, put, this.2.2.1, esc_mid b1 b3]; simp [render, times]
  | cdata c r next hc r2 i2 =>
    obtain ⟨n2, j2⟩ := i2 s.2
    refine go c r next [(none, quoted "<![CDATA[" "]]>" (h.nd c).data)] n2 j2 0 fun m _ ind add nl t g b1 b2 b3 hg => ⟨g, .refl g, ?_⟩
    have := hg.same c
    simp only [writexml, this.1, hc, put, this.2.2.1, s.1]; simp [render, times]
  | comment c r next hc r2 i2 =>
    obtain ⟨n2, j2⟩ := i2 s.2
    refine go c r next [(some 0, quoted "<!--" "-->" (h.nd c).data)] n2 j2 0 fun m _ ind add nl t g b1 b2 b3 hg => ⟨g, .refl g, ?_⟩
    have := hg.same c
    simp only [writexml, this.1, hc, put, this.2.2.1, s.1]; simp [render, times]
  | pi c r next hc r2 i2 =>
    obtain ⟨n2, j2⟩ := i2 s
    refine go c r next [(some 0, quoted "<?" "?>" ((h.nd c).name ++ cs " " ++ (h.nd c).data))] n2 j2 0 fun m _ ind add nl t g b1 b2 b3 hg => ⟨g, .refl g, ?_⟩
    have := hg.same c
    simp only [writexml, this.1, hc, put, this.2.2.1, this.2.1]; simp [render, times]
theorem writeLaw_proven : WriteLaw := by
  intro h l f r s
  obtain ⟨n0, i⟩ := write_ens r s
  exact ⟨n0, fun n hn ind add nl t b1 b2 b3 => i n hn ind add nl t h b1 b2 b3 (.refl h)⟩

/-- `toprettyxml(indent, newl, encoding, standalone)` and `toxml(encoding, standalone)`: of a node the lines of its tree, of a Document the declaration and then the lines of its children, as text, or encoded by the codec if an encoding is given. With an encoding that is not known, nothing is written. The declaration has the encoding if it is given and not empty and standalone if it is not None. -/
def decl (enc : Option T) (alone : Option Bool) : T :=
  match (match enc with | some (c :: r) => some (c :: r) | _ => none), alone with
  | none, none => cs "<?xml version=\"1.0\" ?>"
  | some e, none => cs "<?xml version=\"1.0\" encoding=\"" ++ e ++ cs "\"?>"
  | none, some b => cs (if b then "<?xml version=\"1.0\" standalone=\"yes\"?>" else "<?xml version=\"1.0\" standalone=\"no\"?>")
  | some e, some b => cs "<?xml version=\"1.0\" encoding=\"" ++ e ++ cs (if b then "\" standalone=\"yes\"?>" else "\" standalone=\"no\"?>")
def ToXmlLaw : Prop := ∀ (codec : T → Option (T → T)) (h : H) (x : Nat) (f : Fo) (enc : Option T) (alone : Option Bool) (indent newl : T), f.sound → Blank indent → Blank newl →
  ((h.nd x).ty = 9 ∧ Rep h (h.nd x).kids f) ∨ ((h.nd x).ty ≠ 9 ∧ Rep h [x] f) →
  ∃ n0, ∀ n, n0 ≤ n → ∃ h', Ens h h' ∧
    toprettyxml codec n x indent newl enc alone h = (match enc.map fun e => (e, codec e) with
      | some (e, none) => (.error ⟨"LookupError", [.s (cs "unknown encoding: " ++ e)]⟩, h)
      | some (_, some c) => (.ok (c ((if (h.nd x).ty = 9 then decl enc alone ++ newl else []) ++ render [] indent newl (lines 0 f))), h')
      | none => (.ok ((if (h.nd x).ty = 9 then decl enc alone ++ newl else []) ++ render [] indent newl (lines 0 f)), h')) ∧
    toxml codec n x enc alone h = toprettyxml codec n x [] [] enc alone h
theorem decl_eq (enc : Option T) (alone : Option Bool) (nl : T) :
    cs "<?xml version=\"1.0\" " ++ (cs " ").intercalate ((if full enc = true then [quoted "encoding=\"" "\"" (enc.getD [])] else []) ++
      (match alone with | some b => [quoted "standalone=\"" "\"" (cs (if b then "yes" else "no"))] | none => [])) ++ cs "?>" ++ nl = decl enc alone ++ nl := by
  congr 1
  rcases enc with _ | (_ | ⟨c, r⟩) <;> rcases alone with _ | (_ | _) <;> simp only [decl, full, quoted, List.intercalate, List.intersperse, if_true, if_false, Bool.false_eq_true, List.nil_append, List.append_nil, List.cons_append, List.flatten_cons, List.flatten_nil, Option.getD_some, Option.getD_none]
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · have a : cs "<?xml version=\"1.0\" encoding=\"" = cs "<?xml version=\"1.0\" " ++ cs "encoding=\"" := by decide
    have b : cs "\"?>" = cs "\"" ++ cs "?>" := by decide
    rw [a, b]; simp
  · have a : cs "<?xml version=\"1.0\" encoding=\"" = cs "<?xml version=\"1.0\" " ++ cs "encoding=\"" := by decide
    have b : cs "\" standalone=\"no\"?>" = cs "\"" ++ cs " " ++ cs "standalone=\"" ++ cs "no" ++ cs "\"" ++ cs "?>" := by decide
    rw [a, b]; simp
  · have a : cs "<?xml version=\"1.0\" encoding=\"" = cs "<?xml version=\"1.0\" " ++ cs "encoding=\"" := by decide
    have b : cs "\" standalone=\"yes\"?>" = cs "\"" ++ cs " " ++ cs "standalone=\"" ++ cs "yes" ++ cs "\"" ++ cs "?>" := by decide
    rw [a, b]; simp
theorem toXmlLaw_proven : ToXmlLaw := by
  intro codec h x f enc alone indent newl s b2 b3 hx
  have b0 : Blank [] := fun _ h => by cases h
  rcases hx with ⟨t9, r⟩ | ⟨t9, r⟩
  · obtain ⟨n0, i⟩ := writeLaw_proven h _ f r s
    refine ⟨n0, fun n hn => ?_⟩
    obtain ⟨h', E, q⟩ := i n hn [] indent newl (decl enc alone ++ newl) b0 b2 b3
    refine ⟨h', E, ?_, rfl⟩
    have W : writeDoc n x [] indent newl enc alone ([], h) = (.ok (), (decl enc alone ++ newl ++ render [] indent newl (lines 0 f), h')) := by
      exact (congrArg (fun z => eachW _ _ (z, h)) (decl_eq enc alone newl)).trans q
    unfold toprettyxml
    cases enc with
    | none => simp only [if_pos t9, W]; rfl
    | some e => cases hc : codec e <;> simp only [if_pos t9, W, hc, Option.map_some]
  · obtain ⟨n0, i⟩ := writeLaw_proven h _ f r s
    refine ⟨n0, fun n hn => ?_⟩
    obtain ⟨h', E, q⟩ := i n hn [] indent newl [] b0 b2 b3
    refine ⟨h', E, ?_, rfl⟩
    have W : writexml n x [] indent newl ([], h) = (.ok (), (render [] indent newl (lines 0 f), h')) := by
      rw [eachW_cons] at q
      cases hw : writexml n x [] indent newl ([], h) with
      | mk a b => rw [hw] at q; cases a with
        | error _ => cases q
        | ok _ => simpa [wbnd, eachW] using q
    unfold toprettyxml
    cases enc with
    | none => simp only [if_neg t9, W, List.nil_append]; rfl
    | some e => cases hc : codec e <;> simp only [if_neg t9, W, hc, Option.map_some, List.nil_append]

/-- One node of the classes without children, for all texts: a Text is written with `indent` and `newl` inside the escaping, a CDATA section without them; a comment with `--` and a CDATA section with `]]>` raise and nothing is written. A DocumentType has its ids and its internalSubset as they are; if its name is None, a StringIO raises TypeError after '<!DOCTYPE '. No attribute of the node plays a part but those named. -/
def LeafLaw : Prop := ∀ (h : H) (x n : Nat) (ind add nl t : T),
  ((h.nd x).ty = 3 → writexml (n + 1) x ind add nl (t, h) = (.ok (), (t ++ esc (ind ++ (h.nd x).data ++ nl), h))) ∧
  ((h.nd x).ty = 7 → writexml (n + 1) x ind add nl (t, h) = (.ok (), (t ++ ind ++ cs "<?" ++ (h.nd x).name ++ cs " " ++ (h.nd x).data ++ cs "?>" ++ nl, h))) ∧
  ((h.nd x).ty = 8 → writexml (n + 1) x ind add nl (t, h) = (.error (err "ValueError" "'--' is not allowed in a comment node"), (t, h)) ∧ (∃ a b, (h.nd x).data = a ++ cs "--" ++ b) ∨
    (¬ ∃ a b, (h.nd x).data = a ++ cs "--" ++ b) ∧ writexml (n + 1) x ind add nl (t, h) = (.ok (), (t ++ ind ++ cs "<!--" ++ (h.nd x).data ++ cs "-->" ++ nl, h))) ∧
  ((h.nd x).ty = 4 → writexml (n + 1) x ind add nl (t, h) = (.error (err "ValueError" "']]>' not allowed in a CDATA section"), (t, h)) ∧ (∃ a b, (h.nd x).data = a ++ cs "]]>" ++ b) ∨
    (¬ ∃ a b, (h.nd x).data = a ++ cs "]]>" ++ b) ∧ writexml (n + 1) x ind add nl (t, h) = (.ok (), (t ++ cs "<![CDATA[" ++ (h.nd x).data ++ cs "]]>", h))) ∧
  ((h.nd x).ty = 10 → (h.nd x).noName = true → writexml (n + 1) x ind add nl (t, h) = (.error (err "TypeError" "string argument expected, got 'NoneType'"), (t ++ cs "<!DOCTYPE ", h))) ∧
  ((h.nd x).ty = 10 → (h.nd x).noName = false → writexml (n + 1) x ind add nl (t, h) = (.ok (), (t ++ cs "<!DOCTYPE " ++ (h.nd x).name ++
      (match (h.nd x).pub, (h.nd x).sys with
        | some (p :: ps), s => nl ++ cs "  PUBLIC '" ++ p :: ps ++ cs "'" ++ nl ++ cs "  '" ++ s.getD (cs "None") ++ cs "'"
        | _, some (c :: r) => nl ++ cs "  SYSTEM '" ++ c :: r ++ cs "'"
        | _, _ => []) ++ (match (h.nd x).sub with | some s => cs " [" ++ s ++ cs "]" | none => []) ++ cs ">" ++ nl, h)))
theorem pair_iff (a b : Nat) (t : T) : hasPair a b t = true ↔ ∃ p q, t = p ++ [a, b] ++ q := by
  induction t with
  | nil => simp [hasPair]
  | cons x r ih =>
    cases r with
    | nil =>
      simp only [hasPair, Bool.false_eq_true, false_iff, not_exists]; intro p q h
      have := congrArg List.length h; simp at this; omega
    | cons y r =>
      simp only [hasPair, Bool.or_eq_true, ih, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨p, q, h⟩)
        · exact ⟨[], r, rfl⟩
        · exact ⟨x :: p, q, by rw [h]; rfl⟩
      · rintro ⟨p, q, h⟩
        cases p with
        | nil => simp at h; exact .inl ⟨h.1, h.2.1⟩
        | cons z p => simp only [List.cons_append, List.cons.injEq] at h; exact .inr ⟨p, q, h.2⟩
theorem cd_iff (t : T) : hasCdEnd t = true ↔ ∃ p q, t = p ++ cs "]]>" ++ q := by
  have e : cs "]]>" = [93, 93, 62] := by decide
  rw [e]
  induction t with
  | nil => simp [hasCdEnd]
  | cons x r ih =>
    unfold hasCdEnd
    split
    · next h => cases h; simp only [true_iff]; exact ⟨[], _, rfl⟩
    · next r' h1 h2 =>
      cases h2
      refine ih.trans ?_
      constructor
      · rintro ⟨p, q, h⟩; exact ⟨x :: p, q, by rw [h]; rfl⟩
      · rintro ⟨p, q, h⟩
        cases p with
        | nil => simp at h; exact (h1 q h.1 h.2).elim
        | cons z p => simp only [List.cons_append, List.cons.injEq] at h; exact ⟨p, q, h.2⟩
    · next h => cases h
theorem leafLaw_proven : LeafLaw := by
  intro h x n ind add nl t
  refine ⟨fun hx => ?_, fun hx => ?_, fun hx => ?_, fun hx => ?_, fun hx nn => ?_, fun hx nn => ?_⟩
  · simp [writexml, hx, put, escLaw_proven _ _, esc]
  · simp [writexml, hx, put, quoted]
  · have := pair_iff 45 45 (h.nd x).data
    have e : cs "--" = [45, 45] := by decide
    simp only [writexml, hx, e]
    by_cases hp : hasPair 45 45 (h.nd x).data = true
    · left; rw [if_pos hp]; exact ⟨rfl, this.1 hp⟩
    · right; rw [if_neg hp]; exact ⟨fun hh => hp (this.2 hh), by simp [put, quoted]⟩
  · have := cd_iff (h.nd x).data
    simp only [writexml, hx]
    by_cases hp : hasCdEnd (h.nd x).data = true
    · left; rw [if_pos hp]; exact ⟨rfl, this.1 hp⟩
    · right; rw [if_neg hp]; exact ⟨fun hh => hp (this.2 hh), by simp [put, quoted]⟩
  · simp only [writexml, hx, nn]; rfl
  · simp only [writexml, hx, nn, Bool.false_eq_true, if_false]
    cases (h.nd x).pub with
    | none => cases (h.nd x).sys with
      | none => cases (h.nd x).sub <;> simp [put, full, quoted]
      | some s => cases s <;> cases (h.nd x).sub <;> simp [put, full, quoted]
    | some p => cases p with
      | cons p ps => cases (h.nd x).sys <;> cases (h.nd x).sub <;> simp [put, full, quoted]
      | nil => cases (h.nd x).sys with
        | none => cases (h.nd x).sub <;> simp [put, full, quoted]
        | some s => cases s <;> cases (h.nd x).sub <;> simp [put, full, quoted]
end PyLean.TextLibs.Dom
