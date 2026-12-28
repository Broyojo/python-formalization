import PyLean.TextLibs.Dom.WriteLaw
import PyLean.TextLibs.Dom.Refute

/-! `Document.writexml` (Lib/xml/dom/minidom.py:1830-1842) for every indentation, every tree and every failure, with wrong functions that the law excludes -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Dom.Mend

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Dom

/-- A list of trees with DocumentTypes: a first node, with its children if it is an Element, and those after it -/
inductive Ch
  | nil
  | el (name : T) (attrs : List (T × T)) (kids next : Ch)
  | text (t : T) (next : Ch)
  | cdata (t : T) (next : Ch)
  | comment (t : T) (next : Ch)
  | pi (target data : T) (next : Ch)
  | dt (name : Option T) (pub sys sub : Option T) (next : Ch)
  deriving DecidableEq, Repr
/-- The nodes `l` of the heap are the trees `f`. An Element has the attributes that `_attrs` has, with the keys of that dict as their names. -/
inductive Is (h : H) : List Nat → Ch → Prop
  | nil : Is h [] .nil
  | el (c : Nat) (r : List Nat) (ks next : Ch) : (h.nd c).ty = 1 → Is h (h.nd c).kids ks → Is h r next →
      Is h (c :: r) (.el (h.nd c).name ((attrsOf h c).map fun p => (p.1, (h.nd p.2).data)) ks next)
  | text (c : Nat) (r : List Nat) (next : Ch) : (h.nd c).ty = 3 → Is h r next → Is h (c :: r) (.text (h.nd c).data next)
  | cdata (c : Nat) (r : List Nat) (next : Ch) : (h.nd c).ty = 4 → Is h r next → Is h (c :: r) (.cdata (h.nd c).data next)
  | comment (c : Nat) (r : List Nat) (next : Ch) : (h.nd c).ty = 8 → Is h r next → Is h (c :: r) (.comment (h.nd c).data next)
  | pi (c : Nat) (r : List Nat) (next : Ch) : (h.nd c).ty = 7 → Is h r next → Is h (c :: r) (.pi (h.nd c).name (h.nd c).data next)
  | dt (c : Nat) (r : List Nat) (next : Ch) : (h.nd c).ty = 10 → Is h r next → Is h (c :: r) (.dt (if (h.nd c).noName = true then none else some (h.nd c).name) (h.nd c).pub (h.nd c).sys (h.nd c).sub next)

/-- What is written, and the exception that ends it, if one does -/
abbrev Out := Option E × T
/-- First a; then b, if a did not raise -/
def Out.next (a b : Out) : Out := match a with | (some e, t) => (some e, t) | (none, t) => (b.1, t ++ b.2)
def say (t : T) : Out := (none, t)
def cdataOut (t : T) : Out := if hasCdEnd t = true then (some (err "ValueError" "']]>' not allowed in a CDATA section"), []) else say (cs "<![CDATA[" ++ t ++ cs "]]>")
def dtOut (name : T) (pub sys sub : Option T) (nl : T) : T :=
  cs "<!DOCTYPE " ++ name ++ (match pub, sys with
    | some (p :: ps), s => nl ++ cs "  PUBLIC '" ++ p :: ps ++ cs "'" ++ nl ++ cs "  '" ++ s.getD (cs "None") ++ cs "'"
    | _, some (c :: r) => nl ++ cs "  SYSTEM '" ++ c :: r ++ cs "'"
    | _, _ => []) ++ (match sub with | some s => cs " [" ++ s ++ cs "]" | none => []) ++ cs ">" ++ nl
/-- The content of an Element whose only child is a Text or a CDATA section: no line ends and no indentation -/
def single : Ch → Option Out
  | .text t .nil => some (say (esc t))
  | .cdata t .nil => some (cdataOut t)
  | _ => none
/-- The trees as text: each node begins with the indentation `ind` and ends with `nl`, but a CDATA section and a DocumentType have no indentation and a CDATA section no line end; both are escaped with the data of a Text; the children of an Element are indented by `add` more. -/
def out (add nl : T) : T → Ch → Out
  | _, .nil => say []
  | ind, .el n l ks next => Out.next (if ks = .nil then say (ind ++ tag n l "/>" ++ nl) else match single ks with
      | some c => ((say (ind ++ tag n l ">")).next c).next (say (cs "</" ++ n ++ cs ">" ++ nl))
      | none => ((say (ind ++ tag n l ">" ++ nl)).next (out add nl (ind ++ add) ks)).next (say (ind ++ cs "</" ++ n ++ cs ">" ++ nl))) (out add nl ind next)
  | ind, .text t next => (say (esc (ind ++ t ++ nl))).next (out add nl ind next)
  | ind, .cdata t next => (cdataOut t).next (out add nl ind next)
  | ind, .comment t next => Out.next (if hasPair 45 45 t = true then (some (err "ValueError" "'--' is not allowed in a comment node"), []) else say (ind ++ cs "<!--" ++ t ++ cs "-->" ++ nl)) (out add nl ind next)
  | ind, .pi a b next => (say (ind ++ cs "<?" ++ a ++ cs " " ++ b ++ cs "?>" ++ nl)).next (out add nl ind next)
  | ind, .dt n p s u next => (match n with | some n => say (dtOut n p s u nl) | none => (some (err "TypeError" "string argument expected, got 'NoneType'"), cs "<!DOCTYPE ")).next (out add nl ind next)

/-- The writer had t before. -/
def res (o : Out) (t : T) (h : H) : Wr := (match o.1 with | none => .ok () | some e => .error e, (t ++ o.2, h))
theorem res_next (a b : Out) (t : T) (h : H) : res (a.next b) t h = match a.1 with | none => res b (t ++ a.2) h | some e => res a t h := by
  obtain ⟨x, y⟩ := a; cases x <;> simp [Out.next, res]
abbrev Doc := Nat → Nat → T → T → T → Option T → Option Bool → W → Wr
/-- `d.writexml(writer, indent, addindent, newl, encoding, standalone)` for any texts: the declaration with `newl`, without `indent`, and then the children, each with `indent`. The declaration has the encoding if it is neither None nor empty and standalone if it is not None. The first node with a forbidden text raises ValueError; what is before it is written. A DocumentType with the name None (that of `createDocumentType('', …)`) raises the TypeError of a StringIO, after '<!DOCTYPE '. No node changes, but that an Element may get two empty dicts. (n bounds the depth.) -/
def DocWriteLaw (f : Doc) : Prop := ∀ (h : H) (x : Nat) (ch : Ch), Is h (h.nd x).kids ch → ∃ n0, ∀ n, n0 ≤ n → ∀ ind add nl enc alone t, ∃ h', Ens h h' ∧
  f n x ind add nl enc alone (t, h) = res ((say (decl enc alone ++ nl)).next (out add nl ind ch)) t h'

theorem same2 {h h' : H} (e : Ens h h') (x : Nat) : (h'.nd x).sys = (h.nd x).sys ∧ (h'.nd x).sub = (h.nd x).sub ∧ (h'.nd x).noName = (h.nd x).noName := by
  rcases e.2 x with p | ⟨p1, p2⟩
  · rw [p]; exact ⟨rfl, rfl, rfl⟩
  · rw [p2]; exact ⟨rfl, rfl, rfl⟩
theorem is_shape {h : H} {l : List Nat} {f : Ch} (r : Is h l f) : (f = .nil → l = []) ∧ (∀ x, single f = some x → ∃ k, l = [k] ∧ (((h.nd k).ty = 3 ∧ x = say (esc (h.nd k).data)) ∨ ((h.nd k).ty = 4 ∧ x = cdataOut (h.nd k).data))) ∧
    (f ≠ .nil → single f = none → ∃ k r, l = k :: r ∧ ¬(r = [] ∧ isText (h.nd k).ty = true)) := by
  cases r with
  | nil => exact ⟨fun _ => rfl, (fun x hx => by cases hx), fun h => absurd rfl h⟩
  | el c r ks nx hc r1 r2 => exact ⟨(fun h => by cases h), (fun x hx => by cases hx), fun _ _ => ⟨c, r, rfl, by rw [hc]; simp [isText]⟩⟩
  | comment c r nx hc r2 => exact ⟨(fun h => by cases h), (fun x hx => by cases hx), fun _ _ => ⟨c, r, rfl, by rw [hc]; simp [isText]⟩⟩
  | pi c r nx hc r2 => exact ⟨(fun h => by cases h), (fun x hx => by cases hx), fun _ _ => ⟨c, r, rfl, by rw [hc]; simp [isText]⟩⟩
  | dt c r nx hc r2 => exact ⟨(fun h => by cases h), (fun x hx => by cases hx), fun _ _ => ⟨c, r, rfl, by rw [hc]; simp [isText]⟩⟩
  | text c r nx hc r2 =>
    refine ⟨(fun h => by cases h), fun x hx => ?_, fun _ ho => ⟨c, r, rfl, fun hh => ?_⟩⟩
    · cases r2 <;> cases hx
      exact ⟨c, rfl, .inl ⟨hc, rfl⟩⟩
    · obtain ⟨rfl, _⟩ := hh; cases r2; cases ho
  | cdata c r nx hc r2 =>
    refine ⟨(fun h => by cases h), fun x hx => ?_, fun _ ho => ⟨c, r, rfl, fun hh => ?_⟩⟩
    · cases r2 <;> cases hx
      exact ⟨c, rfl, .inr ⟨hc, rfl⟩⟩
    · obtain ⟨rfl, _⟩ := hh; cases r2; cases ho
theorem write_all {h : H} {l : List Nat} {f : Ch} (r : Is h l f) : ∃ n0, ∀ n, n0 ≤ n → ∀ ind add nl t g, Ens h g →
    ∃ h', Ens g h' ∧ eachW (fun c w => writexml n c ind add nl w) l (t, g) = res (out add nl ind f) t h' := by
  have go : ∀ (c : Nat) (r : List Nat) (next : Ch) (x : T → T → T → Out) (n2 : Nat),
      (∀ n, n2 ≤ n → ∀ ind add nl t g, Ens h g → ∃ h', Ens g h' ∧ eachW (fun c w => writexml n c ind add nl w) r (t, g) = res (out add nl ind next) t h') →
      ∀ n1, (∀ m, n1 ≤ m → ∀ ind add nl t g, Ens h g → ∃ h', Ens g h' ∧ writexml (m + 1) c ind add nl (t, g) = res (x ind add nl) t h') →
      ∃ n0, ∀ n, n0 ≤ n → ∀ ind add nl t g, Ens h g →
        ∃ h', Ens g h' ∧ eachW (fun c w => writexml n c ind add nl w) (c :: r) (t, g) = res ((x ind add nl).next (out add nl ind next)) t h' := by
    intro c r next x n2 i2 n1 i1
    refine ⟨max (n1 + 1) n2, fun n hn ind add nl t g hg => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨g1, E1, q1⟩ := i1 m (by omega) ind add nl t g hg
    rw [eachW_cons, q1]
    cases hx : x ind add nl with
    | mk e s =>
      cases e with
      | some e => exact ⟨g1, E1, rfl⟩
      | none =>
        obtain ⟨g2, E2, q2⟩ := i2 (m + 1) (by omega) ind add nl (t ++ s) g1 (hg.trans E1)
        refine ⟨g2, E1.trans E2, ?_⟩
        rw [res_next]; exact q2
  induction r with
  | nil => exact ⟨0, fun n _ ind add nl t g _ => ⟨g, .refl g, by simp [eachW, res, out, say]⟩⟩
  | el c r ks next hc r1 r2 i1 i2 =>
    obtain ⟨n1, j1⟩ := i1
    obtain ⟨n2, j2⟩ := i2
    obtain ⟨s1, s2, s3⟩ := is_shape r1
    refine go c r next (fun ind add nl => _) n2 j2 (n1 + 1) fun m hm ind add nl t g hg => ?_
    have E := hg.trans (ens_ensure c g)
    obtain ⟨e1, e2, e3, e4, e5, _⟩ := hg.same c
    obtain ⟨f1, f2, f3, f4, f5, _⟩ := E.same c
    have at0 : ∀ q, putAttrs (ensure c g) (attrsOf (ensure c g) c) q = q ++ atts ((attrsOf h c).map fun p => (p.1, (h.nd p.2).data)) := fun q => by
      rw [putAttrs_eq, f5, List.map_congr_left (fun p _ => by rw [(E.same p.2).2.2.1])]
    unfold writexml
    simp only [e1, hc, e2, e4, put, at0]
    by_cases k0 : ks = .nil
    · rw [s1 k0, if_pos k0]
      exact ⟨ensure c g, ens_ensure c g, by simp [res, say, tag, List.append_assoc]⟩
    · rw [if_neg k0]
      cases ho : single ks with
      | some x =>
        obtain ⟨k, hk, hx⟩ := s2 x ho
        obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
        have tk := E.same k
        refine ⟨ensure c g, ens_ensure c g, ?_⟩
        rcases hx with ⟨h3, rfl⟩ | ⟨h4, rfl⟩
        · simp [hk, writexml, tk.1, h3, isText, wbnd, put, tk.2.2.1, res, say, Out.next, quoted, tag, List.append_assoc, escLaw_proven _ _, esc]
        · by_cases hs : hasCdEnd (h.nd k).data = true
          · simp [hk, writexml, tk.1, h4, isText, wbnd, put, tk.2.2.1, res, say, Out.next, cdataOut, quoted, tag, List.append_assoc, hs]
          · simp [hk, writexml, tk.1, h4, isText, wbnd, put, tk.2.2.1, res, say, Out.next, cdataOut, quoted, tag, List.append_assoc, hs]
      | none =>
        obtain ⟨k, r', hk, hx⟩ := s3 k0 ho
        have tk := E.same k
        obtain ⟨g1, E1, q1⟩ := j1 m (by omega) (ind ++ add) add nl (t ++ (ind ++ cs "<" ++ (h.nd c).name) ++ atts ((attrsOf h c).map fun p => (p.1, (h.nd p.2).data)) ++ cs ">" ++ nl) (ensure c g) E
        rw [hk] at q1
        refine ⟨g1, (ens_ensure c g).trans E1, ?_⟩
        simp only [hk]
        rw [if_neg (by simp only [tk.1]; exact hx), q1]
        cases hy : out add nl (ind ++ add) ks with
        | mk e s => cases e <;> simp [res, say, Out.next, wbnd, quoted, tag, List.append_assoc]
  | text c r next hc r2 i2 =>
    obtain ⟨n2, j2⟩ := i2
    refine go c r next (fun ind add nl => _) n2 j2 0 fun m _ ind add nl t g hg => ⟨g, .refl g, ?_⟩
    have := hg.same c
    simp only [writexml, this.1, hc, put, this.2.2.1, escLaw_proven _ _]; rfl
  | cdata c r next hc r2 i2 =>
    obtain ⟨n2, j2⟩ := i2
    refine go c r next (fun ind add nl => _) n2 j2 0 fun m _ ind add nl t g hg => ⟨g, .refl g, ?_⟩
    have := hg.same c
    simp only [writexml, this.1, hc, put, this.2.2.1, cdataOut]
    split <;> simp [res, say, quoted]
  | comment c r next hc r2 i2 =>
    obtain ⟨n2, j2⟩ := i2
    refine go c r next (fun ind add nl => _) n2 j2 0 fun m _ ind add nl t g hg => ⟨g, .refl g, ?_⟩
    have := hg.same c
    simp only [writexml, this.1, hc, put, this.2.2.1]
    split <;> simp [res, say, quoted]
  | pi c r next hc r2 i2 =>
    obtain ⟨n2, j2⟩ := i2
    refine go c r next (fun ind add nl => _) n2 j2 0 fun m _ ind add nl t g hg => ⟨g, .refl g, ?_⟩
    have := hg.same c
    simp only [writexml, this.1, hc, put, this.2.2.1, this.2.1]; simp [res, say, quoted]
  | dt c r next hc r2 i2 =>
    obtain ⟨n2, j2⟩ := i2
    refine go c r next (fun ind add nl => _) n2 j2 0 fun m _ ind add nl t g hg => ⟨g, .refl g, ?_⟩
    have := hg.same c
    have L0 := (leafLaw_proven g c m ind add nl t).2.2.2.2
    rw [(same2 hg c).2.2] at L0
    cases nn : (h.nd c).noName with
    | true => rw [L0.1 (this.1.trans hc) nn]; rfl
    | false =>
    rw [L0.2 (this.1.trans hc) nn, this.2.1, this.2.2.2.2.2, (same2 hg c).1, (same2 hg c).2.1, if_neg (by decide)]
    simp only [res, say, dtOut]
    rcases (h.nd c).pub with _ | _ | ⟨p, ps⟩ <;> rcases (h.nd c).sys with _ | _ | ⟨q, qs⟩ <;> rcases (h.nd c).sub with _ | u <;> simp
theorem docWriteLaw_proven : DocWriteLaw writeDoc := by
  intro h x ch r
  obtain ⟨n0, i⟩ := write_all r
  refine ⟨n0, fun n hn ind add nl enc alone t => ?_⟩
  obtain ⟨h', E, q⟩ := i n hn ind add nl (t ++ (decl enc alone ++ nl)) h (.refl h)
  refine ⟨h', E, ?_⟩
  rw [res_next]
  exact (congrArg (fun z => eachW _ _ (t ++ z, h)) (decl_eq enc alone nl)).trans q

/-! ### Wrong functions -/
/-- A Document with a DocumentType a and a comment -/
def small (c : T) : H := heap [{ ty := 9, name := cs "#document", kids := [1, 2] }, { ty := 10, name := cs "a" }, { ty := 8, name := cs "#comment", data := c }]
theorem small_is (c : T) : Is (small c) ((small c).nd 0).kids (.dt (some (cs "a")) none none none (.comment c .nil)) := .dt 1 [2] _ rfl (.comment 2 [] _ rfl .nil)
/-- the children are written without indentation -/
theorem docWrite_wrong1 : ¬ DocWriteLaw fun n x _ add nl enc alone w => writeDoc n x [] add nl enc alone w := fun H => by
  obtain ⟨n0, i⟩ := H _ 0 _ (small_is [])
  obtain ⟨h', _, q⟩ := i (n0 + 1) (by omega) [32] [] [] none none []
  have : cs "<?xml version=\"1.0\" ?><!DOCTYPE a><!---->" = cs "<?xml version=\"1.0\" ?><!DOCTYPE a> <!---->" := congrArg (·.2.1) q
  revert this; decide
/-- the declaration is indented too -/
theorem docWrite_wrong2 : ¬ DocWriteLaw fun n x ind add nl enc alone w => writeDoc n x ind add nl enc alone (put ind w) := fun H => by
  obtain ⟨n0, i⟩ := H _ 0 _ (small_is [])
  obtain ⟨h', _, q⟩ := i (n0 + 1) (by omega) [32] [] [] none none []
  have : cs " <?xml version=\"1.0\" ?><!DOCTYPE a> <!---->" = cs "<?xml version=\"1.0\" ?><!DOCTYPE a> <!---->" := congrArg (·.2.1) q
  revert this; decide
/-- the DocumentType is left out -/
theorem docWrite_wrong3 : ¬ DocWriteLaw fun n x ind add nl enc alone w => writeDoc n x ind add nl enc alone (w.1, w.2.sKids x ((w.2.nd x).kids.filter fun k => (w.2.nd k).ty ≠ 10)) := fun H => by
  obtain ⟨n0, i⟩ := H _ 0 _ (small_is [])
  obtain ⟨h', _, q⟩ := i (n0 + 1) (by omega) [] [] [] none none []
  have : cs "<?xml version=\"1.0\" ?><!---->" = cs "<?xml version=\"1.0\" ?><!DOCTYPE a><!---->" := congrArg (·.2.1) q
  revert this; decide
/-- standalone=False is taken as not given -/
theorem docWrite_wrong4 : ¬ DocWriteLaw fun n x ind add nl enc alone w => writeDoc n x ind add nl enc (if alone = some false then none else alone) w := fun H => by
  obtain ⟨n0, i⟩ := H _ 0 _ (small_is [])
  obtain ⟨h', _, q⟩ := i (n0 + 1) (by omega) [] [] [] none (some false) []
  have : cs "<?xml version=\"1.0\" ?><!DOCTYPE a><!---->" = cs "<?xml version=\"1.0\" standalone=\"no\"?><!DOCTYPE a><!---->" := congrArg (·.2.1) q
  revert this; decide
/-- a child that raises is passed over -/
theorem docWrite_wrong5 : ¬ DocWriteLaw fun n x ind add nl enc alone w => (.ok (), (writeDoc n x ind add nl enc alone w).2) := fun H => by
  obtain ⟨n0, i⟩ := H _ 0 _ (small_is [45, 45])
  obtain ⟨h', _, q⟩ := i (n0 + 1) (by omega) [] [] [] none none []
  have : some () = none := congrArg (·.1.toOption) q
  cases this
/-- A Document with a DocumentType that has no name, and a comment -/
def nameless : H := heap [{ ty := 9, name := cs "#document", kids := [1, 2] }, { ty := 10, noName := true }, { ty := 8, name := cs "#comment" }]
theorem nameless_is : Is nameless (nameless.nd 0).kids (.dt none none none none (.comment [] .nil)) := .dt 1 [2] _ rfl (.comment 2 [] _ rfl .nil)
/-- the name None is written as an empty name -/
theorem docWrite_wrong6 : ¬ DocWriteLaw fun n x ind add nl enc alone w => writeDoc n x ind add nl enc alone (w.1, { w.2 with nd := fun j => { w.2.nd j with noName := false } }) := fun H => by
  obtain ⟨n0, i⟩ := H _ 0 _ nameless_is
  obtain ⟨h', _, q⟩ := i (n0 + 1) (by omega) [] [] [] none none []
  have : some () = none := congrArg (·.1.toOption) q
  cases this
/-- the name None raises before anything of the DocumentType is written -/
theorem docWrite_wrong7 : ¬ DocWriteLaw fun n x ind add nl enc alone w => match writeDoc n x ind add nl enc alone w with
    | (.error e, w) => (.error e, (if e = noText then w.1.take (w.1.length - 10) else w.1, w.2))
    | r => r := fun H => by
  obtain ⟨n0, i⟩ := H _ 0 _ nameless_is
  obtain ⟨h', _, q⟩ := i (n0 + 1) (by omega) [] [] [] none none []
  have : cs "<?xml version=\"1.0\" ?>" = cs "<?xml version=\"1.0\" ?><!DOCTYPE " := congrArg (·.2.1) q
  revert this; decide
end PyLean.TextLibs.Dom.Mend
