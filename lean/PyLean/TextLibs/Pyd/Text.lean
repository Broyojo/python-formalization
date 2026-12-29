import PyLean.TextLibs.Dt.Script

/-! Lib/pydoc.py: the text helpers and getdoc (:119-216), with their laws. The frame is that of Pdb/Out.lean. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Pdb.Out.Dt
open PyLean.TextLibs.Bd (T)

/-! ### Values of the wrong type -/
/-- `v.n` for a method n that a text has -/
def asText (v : V) (n : String) : M T := match v with
  | .str t => return t
  | v => if plain v = true then raise (noAttrOf v n) else raise badShape
def AsText {β : Type} (v : V) (n : String) (s : S) (y : R β) (K : T → Prop) : Prop := (∀ t, v = .str t → K t) ∧ ((∀ t, v ≠ .str t) → (plain v = true → y = (.error (noAttrOf v n), s)) ∧ (¬plain v = true → y = (.error badShape, s)))
/-- What a text gives, and the exception for a value that is none -/
def textOr (v : V) (x : V → X) : M T := match v with
  | .str t => return t
  | v => if plain v = true then raise (x v) else raise badShape
def TextOr {β : Type} (v : V) (x : V → X) (s : S) (y : R β) (K : T → Prop) : Prop := (∀ t, v = .str t → K t) ∧ ((∀ t, v ≠ .str t) → (plain v = true → y = (.error (x v), s)) ∧ (¬plain v = true → y = (.error badShape, s)))
theorem textOr_iff {β : Type} {v x} {s : S} {y : R β} {K} {k : T → S → R β} {w} (h : ∀ t, K t ↔ y = k t s) : TextOr v x s y K ↔ y = Then (textOr v x w s) k := by
  by_cases q : ∃ t, v = .str t
  · obtain ⟨t, rfl⟩ := q; exact ⟨fun l => (h t).1 (l.1 t rfl), fun l => ⟨fun _ p => (by cases p; exact (h _).2 l), fun n => absurd rfl (n t)⟩⟩
  · have n : ∀ t, v ≠ .str t := fun t p => q ⟨t, p⟩
    have e : textOr v x = if plain v = true then raise (x v) else raise badShape := by cases v <;> first | exact absurd rfl (n _) | rfl
    rw [e, ite_run, then_ite]
    have z := if_iff (c := plain v = true) (y := y) (A := y = (.error (x v), s)) (B := y = (.error badShape, s)) Iff.rfl Iff.rfl
    exact ⟨fun l => z.1 (l.2 n), fun l => ⟨fun t p => absurd p (n t), fun _ => z.2 l⟩⟩
theorem asText_iff {β : Type} {v n} {s : S} {y : R β} {K} {k : T → S → R β} {w} (h : ∀ t, K t ↔ y = k t s) : AsText v n s y K ↔ y = Then (asText v n w s) k := textOr_iff (x := fun v => noAttrOf v n) h
def noLen (v : V) : X := typeX (cs "object of type '" ++ (typeName v ++ cs "' has no len()"))
def noIn (v : V) : X := typeX (cs "argument of type '" ++ (typeName v ++ cs "' is not a container or iterable"))
/-- `a != b` -/
def neM (a b : V) : M V := if plain a = true ∧ plain b = true then return .bool (!sameV a b) else call "!=" [a, b]
def Differs {β : Type} (a b : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop :=
  (plain a = true ∧ plain b = true → (Same a b → K (.bool false) s) ∧ (¬Same a b → K (.bool true) s)) ∧ (¬(plain a = true ∧ plain b = true) → On (w.ask "!=" [a, b] s) y K)
theorem differs_iff {β : Type} {a b w s} {y : R β} {K : V → S → Prop} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Differs a b w s y K ↔ y = Then (neM a b w s) k := by
  unfold Differs neM; rw [ite_run, then_ite]
  refine if_iff ?_ (on_iff h)
  have e : Same a b ↔ sameV a b = true := (same_iff a b).trans ⟨fun q => q.elim id fun q => q ▸ sameV_refl a, .inl⟩
  rw [e, pure_run, then_ok]
  cases sameV a b with
  | true => exact ⟨fun l => (h _ _).1 (l.1 rfl), fun l => ⟨fun _ => (h _ _).2 l, fun q => absurd rfl q⟩⟩
  | false => exact ⟨fun l => (h _ _).1 (l.2 (by decide)), fun l => ⟨fun q => (by cases q), fun _ => (h _ _).2 l⟩⟩

/-! ### pathdirs (:119-129) -/
def goDirs : List V → List T → List T → M V
  | [], dirs, _ => return V.list (dirs.map .str)
  | d :: l, dirs, norms => do
    let a ← text (← call "os.path.abspath" [if d.truth = true then d else st "."])
    let n ← text (← call "os.path.normcase" [.str a])
    if n ∈ norms then goDirs l dirs norms
    else if (← call "os.path.isdir" [.str a]).truth = true then goDirs l (dirs ++ [a]) (norms ++ [n]) else goDirs l dirs norms
def pathDirs : M V := do goDirs (← listM (← modA "sys" "path")) [] []
/-- Each entry, `'.'` for an empty one, becomes absolute, and is taken when it is a directory and its normal form is not that of one that was taken before. -/
def DirsAt (w : World) (y : R V) : List V → List T → List T → S → Prop
  | [], dirs, _, s => y = (.ok (V.list (dirs.map .str)), s)
  | d :: l, dirs, norms, s => ∀ e, (d.truth = true → e = d) → (¬d.truth = true → e = .str (cs ".")) → On (w.ask "os.path.abspath" [e] s) y fun a s => IsText a s y fun a => On (w.ask "os.path.normcase" [.str a] s) y fun n s => IsText n s y fun n =>
    (n ∈ norms → DirsAt w y l dirs norms s) ∧ (¬n ∈ norms → On (w.ask "os.path.isdir" [.str a] s) y fun b s => (b.truth = true → DirsAt w y l (dirs ++ [a]) (norms ++ [n]) s) ∧ (¬b.truth = true → DirsAt w y l dirs norms s))
def PathDirsAt (w : World) (s : S) (y : R V) : Prop := OfMod s "sys" "path" y fun p => IsList p s y fun l => DirsAt w y l [] [] s
theorem dirs_iff {w y} : ∀ l ds ns s, DirsAt w y l ds ns s ↔ y = goDirs l ds ns w s
  | [], _, _, _ => Iff.rfl
  | d :: l, ds, ns, s => by
    have e : ∀ (P : V → Prop), (∀ e, (d.truth = true → e = d) → (¬d.truth = true → e = .str (cs ".")) → P e) ↔ P (if d.truth = true then d else st ".") := fun P => by
      by_cases h : d.truth = true <;> simp [h, st]
    unfold DirsAt goDirs; simp only [e, bind_run, ite_run, ask_run]
    exact on_iff fun _ _ => isText_iff fun _ => on_iff fun _ _ => isText_iff fun _ => if_iff (dirs_iff _ _ _ _) (on_iff fun _ _ => if_iff (dirs_iff _ _ _ _) (dirs_iff _ _ _ _))
theorem pathDirs_iff {w s y} : PathDirsAt w s y ↔ y = pathDirs w s := by unfold pathDirs; simp only [bind_run]; exact ofMod_iff fun _ => isList_iff fun _ => dirs_iff _ _ _ _

/-! ### _getdoc, getdoc, splitdoc (:131-148) -/
def docOf (o : V) : M V := call "inspect.getdoc" [o] [(cs "fallback_to_class_doc", .bool false), (cs "inherit_class_doc", .bool false)]
/-- `re.sub('^ *\n', '', t)` -/
def noFirst (t : T) : T := match t.dropWhile (· == 32) with | 10 :: r => r | _ => t
def getDoc (o : V) : M V := do
  let d ← docOf o
  let r ← (if d.truth = true then return d else call "inspect.getcomments" [o])
  if r.truth = true then return .str (noFirst (Pdb.rstrip (← text r))) else return st ""
/-- A first line of blanks only is taken off. -/
def NoFirst (t r : T) : Prop := (∀ b u, t = b ++ 10 :: u → (∀ c ∈ b, c = 32) → r = u) ∧ ((¬∃ b u, t = b ++ 10 :: u ∧ ∀ c ∈ b, c = 32) → r = t)
theorem noFirst_iff {t r} : NoFirst t r ↔ r = noFirst t := by
  have drop : ∀ (b u : T), (∀ c ∈ b, c = 32) → (b ++ 10 :: u).dropWhile (· == 32) = 10 :: u := fun b u h => (takeWhile_stop (fun c hc => by simp [h c hc]) fun c hc => by cases hc; rfl).2
  have key : ∀ b u, t = b ++ 10 :: u → (∀ c ∈ b, c = 32) → noFirst t = u := fun b u e h => by unfold noFirst; rw [e, drop b u h]; rfl
  have other : (¬∃ b u, t = b ++ 10 :: u ∧ ∀ c ∈ b, c = 32) → noFirst t = t := fun n => by
    unfold noFirst; split
    · rename_i r e; exact absurd ⟨t.takeWhile (· == 32), r, by rw [← e, List.takeWhile_append_dropWhile], fun c hc => by simpa using Pdb.mem_takeWhile hc⟩ n
    · rfl
  constructor
  · intro ⟨h1, h2⟩
    by_cases q : ∃ b u, t = b ++ 10 :: u ∧ ∀ c ∈ b, c = 32
    · obtain ⟨b, u, e, h⟩ := q; rw [h1 b u e h, key b u e h]
    · rw [h2 q, other q]
  · rintro rfl; exact ⟨key, other⟩
def DocOfAt (o : V) (w : World) (s : S) (y : R V) : Prop := y = w.ask "inspect.getdoc" [o] s [(cs "fallback_to_class_doc", .bool false), (cs "inherit_class_doc", .bool false)]
/-- The docstring, or the comments when it is false; without the white space at its end, and without a first line of blanks; `''` when both are false -/
def GetDocAt (o : V) (w : World) (s : S) (y : R V) : Prop := Step (DocOfAt o w s) y fun d s => Step (Choice (d.truth = true) (.ok d, s) (w.ask "inspect.getcomments" [o] s)) y fun r s =>
  (r.truth = true → IsText r s y fun t => ∀ u, Stripped t u → ∀ v, NoFirst u v → y = (.ok (.str v), s)) ∧ (¬r.truth = true → y = (.ok (.str []), s))
theorem getDoc_iff {o w s y} : GetDocAt o w s y ↔ y = getDoc o w s := by
  unfold getDoc GetDocAt; simp only [bind_run, ite_run, ask_run, the_iff fun _ => stripped_iff, the_iff fun _ => noFirst_iff]
  exact step_iff (fun _ => Iff.rfl) fun _ _ => step_iff (fun _ => choice_iff) fun _ _ => if_iff (isText_iff fun _ => Iff.rfl) Iff.rfl
/-- The lines of the text without the white space around it -/
def splitDocT (t : T) : T × T := match splitC 10 (Bd.strip t) with
  | [] => ([], [])
  | [l] => (l, [])
  | l :: m :: r => if Pdb.rstrip m = [] then (l, joinC 10 r) else ([], joinC 10 (l :: m :: r))
def splitDoc (v : V) : M V := do let t ← asText v "strip"; return V.list [.str (splitDocT t).1, .str (splitDocT t).2]
/-- r is t without the white space at its two ends. -/
def Inner (t r : T) : Prop := ∃ a u, t = a ++ u ∧ (∀ c ∈ a, UnicodeObj.isSpace c = true) ∧ (∀ c, u.head? = some c → UnicodeObj.isSpace c = false) ∧ Stripped u r
theorem inner_iff {t r} : Inner t r ↔ r = Bd.strip t := by
  constructor
  · rintro ⟨a, u, rfl, h1, h2, h3⟩
    rw [stripped_iff.1 h3]; show _ = Pdb.rstrip ((a ++ u).dropWhile UnicodeObj.isSpace)
    rw [(takeWhile_stop h1 h2).2]
  · rintro rfl
    refine ⟨t.takeWhile UnicodeObj.isSpace, t.dropWhile UnicodeObj.isSpace, (List.takeWhile_append_dropWhile).symm, fun c hc => Pdb.mem_takeWhile hc, fun c hc => ?_, stripped_iff.2 rfl⟩
    have := List.head?_dropWhile_not (p := UnicodeObj.isSpace) (l := t); rw [hc] at this; simpa using this
/-- A text of one line is the synopsis; the first line is, when the second is white; else there is none. -/
def SplitDocT (t a b : T) : Prop := ∀ u, Inner t u → ∀ ls, Parts 10 u ls → (∀ l, ls = [l] → a = l ∧ b = []) ∧
  (∀ l m r, ls = l :: m :: r → ((∀ c ∈ m, UnicodeObj.isSpace c = true) → a = l ∧ b = joinC 10 r) ∧ ((¬∀ c ∈ m, UnicodeObj.isSpace c = true) → a = [] ∧ b = u))
theorem rstrip_nil {m : T} : Pdb.rstrip m = [] ↔ ∀ c ∈ m, UnicodeObj.isSpace c = true := by
  constructor
  · intro h; obtain ⟨b, e, h1, _⟩ := rstrip_stripped m; rw [h] at e; rw [e]; exact h1
  · intro h; exact (stripped_iff.1 (show Stripped m [] from ⟨m, rfl, h, fun _ q => nomatch q⟩)).symm
theorem splitDocT_iff {t a b} : SplitDocT t a b ↔ a = (splitDocT t).1 ∧ b = (splitDocT t).2 := by
  unfold SplitDocT splitDocT; simp only [the_iff fun _ => inner_iff, the_iff fun _ => parts_iff]
  have hj := (parts_iff.2 rfl : Parts 10 (Bd.strip t) (splitC 10 (Bd.strip t))).2.2
  cases h : splitC 10 (Bd.strip t) with
  | nil => exact absurd h (splitC_ne _ _)
  | cons l r => cases r with
    | nil => simp
    | cons m r =>
      rw [h] at hj
      simp only [List.cons.injEq, reduceCtorEq, and_false, false_implies, implies_true, true_and, ← rstrip_nil]
      by_cases q : Pdb.rstrip m = []
      · simp only [q, if_true]; exact ⟨fun h => (h l m r ⟨rfl, rfl, rfl⟩).1 q, fun h => by rintro _ _ _ ⟨rfl, rfl, rfl⟩; exact ⟨fun _ => h, fun n => absurd q n⟩⟩
      · simp only [q, if_false, ← hj]; exact ⟨fun h => (h l m r ⟨rfl, rfl, rfl⟩).2 q, fun h => by rintro _ _ _ ⟨rfl, rfl, rfl⟩; exact ⟨fun n => absurd n q, fun _ => h⟩⟩
def SplitDocAt (v : V) (s : S) (y : R V) : Prop := AsText v "strip" s y fun t => ∀ a b, SplitDocT t a b → y = (.ok (V.list [.str a, .str b]), s)
theorem splitDoc_iff {v w s y} : SplitDocAt v s y ↔ y = splitDoc v w s := by
  unfold splitDoc SplitDocAt; simp only [bind_run, splitDocT_iff]
  exact asText_iff fun _ => ⟨fun h => h _ _ ⟨rfl, rfl⟩, fun h _ _ ⟨h1, h2⟩ => by rw [h1, h2]; exact h⟩

/-! ### _getargspec (:150-169) -/
/-- `'(' + argspec[m.end():]` for the match of `\(\w+(?:(?=\))|,\s*(?:/(?:(?=\))|,\s*))?)`, and the text itself without one -/
def unbind (t : T) : T := match t with
  | 40 :: r => if r.takeWhile wordC = [] then t else match r.dropWhile wordC with
    | 41 :: u => 40 :: 41 :: u
    | 44 :: u => match u.dropWhile UnicodeObj.isSpace with
      | 47 :: 41 :: v => 40 :: 41 :: v
      | 47 :: 44 :: v => 40 :: v.dropWhile UnicodeObj.isSpace
      | v => 40 :: v
    | _ => t
  | _ => t
def lenM (v : V) : M Int := match v with
  | .str t => return t.length
  | v => if plain v = true then raise (noLen v) else do number (← call "len" [v])
def argText (o : V) : M V := do
  let a ← call "getattr" [o, st "__text_signature__", .none]
  if a.truth = true then
    let t ← text a
    let t := if t.take 2 = cs "($" then 40 :: t.drop 2 else t
    if (← call "getattr" [o, st "__self__", .none]) = .none then return .str t else return .str (unbind t)
  else return a
def argSpec (o : V) : M V := tryX (do
  let g ← call "inspect.signature" [o] [(cs "annotation_format", .meth (cs "Format.STRING"))]
  if g.truth = true then
    let name ← call "getattr" [o, st "__name__", st ""]
    let width ← (if name = st "<lambda>" then return .none else do return .int (80 - (← lenM name)))
    call "signature.format" [g] [(cs "max_width", width), (cs "quote_annotation_strings", .bool false)]
  else return .none) ["ValueError", "TypeError"] fun _ => argText o
def Word (t : T) : Prop := t ≠ [] ∧ ∀ c ∈ t, wordC c = true
def Blank_ (t : T) : Prop := ∀ c ∈ t, UnicodeObj.isSpace c = true
def Begun (t : T) : Prop := ∀ c, t.head? = some c → UnicodeObj.isSpace c = false
/-- The first name behind the parenthesis goes, with the comma and the white space behind it, and with a / that stands alone there. A text of another shape stays. -/
def Unbound (t r : T) : Prop :=
  (∀ n u, Word n → t = 40 :: n ++ 41 :: u → r = 40 :: 41 :: u) ∧
  (∀ n a u, Word n → Blank_ a → Begun u → t = 40 :: n ++ 44 :: a ++ u →
    (∀ v, u = 47 :: 41 :: v → r = 40 :: 41 :: v) ∧ (∀ b v, Blank_ b → Begun v → u = 47 :: 44 :: b ++ v → r = 40 :: v) ∧ ((∀ v, u ≠ 47 :: 41 :: v) → (∀ v, u ≠ 47 :: 44 :: v) → r = 40 :: u)) ∧
  ((∀ n c u, Word n → c = 41 ∨ c = 44 → t ≠ 40 :: n ++ c :: u) → r = t)
theorem word_cut {n u : T} {c : Nat} (h : Word n) (hc : wordC c = false) : (n ++ c :: u).takeWhile wordC = n ∧ (n ++ c :: u).dropWhile wordC = c :: u := takeWhile_stop h.2 fun _ q => by cases q; exact hc
theorem unbind_law (t : T) : Unbound t (unbind t) := by
  have w1 : wordC 41 = false := by decide
  have w2 : wordC 44 = false := by decide
  refine ⟨fun n u h e => ?_, fun n a u h h1 h2 e => ?_, fun h => ?_⟩
  · subst e; show unbind (40 :: (n ++ 41 :: u)) = _
    unfold unbind; simp only [(word_cut h w1).1, (word_cut h w1).2, h.1, if_false]
  · have e2 : t = 40 :: (n ++ 44 :: (a ++ u)) := by rw [e]; simp
    subst e2
    have ed := (takeWhile_stop (p := UnicodeObj.isSpace) h1 h2).2
    refine ⟨fun v hv => ?_, fun b v hb hv q => ?_, fun n1 n2 => ?_⟩
    · subst hv; unfold unbind; simp only [(word_cut h w2).1, (word_cut h w2).2, h.1, if_false, ed]
    · subst q
      have ed' : (a ++ 47 :: 44 :: (b ++ v)).dropWhile UnicodeObj.isSpace = 47 :: 44 :: (b ++ v) := by simpa using ed
      unfold unbind; simp only [(word_cut h w2).1, (word_cut h w2).2, h.1, if_false, List.cons_append, ed', (takeWhile_stop (p := UnicodeObj.isSpace) hb hv).2]
    · unfold unbind; simp only [(word_cut h w2).1, (word_cut h w2).2, h.1, if_false, ed]
  · unfold unbind; split
    · rename_i r
      by_cases q : r.takeWhile wordC = []
      · rw [if_pos q]
      · rw [if_neg q]
        have hw : Word (r.takeWhile wordC) := ⟨q, fun c hc => Pdb.mem_takeWhile hc⟩
        have hr : ∀ x, r.dropWhile wordC = x → 40 :: r = 40 :: r.takeWhile wordC ++ x := fun x hx => by rw [← hx, List.cons_append, List.takeWhile_append_dropWhile]
        split
        · rename_i u hu; exact absurd (hr _ hu) (h _ _ _ hw (.inl rfl))
        · rename_i u hu; exact absurd (hr _ hu) (h _ _ _ hw (.inr rfl))
        · rfl
    · rfl
theorem unbound_iff {t r} : Unbound t r ↔ r = unbind t := by
  constructor
  · intro ⟨h1, h2, h3⟩
    obtain ⟨k1, k2, k3⟩ := unbind_law t
    by_cases q : ∃ n c u, Word n ∧ (c = 41 ∨ c = 44) ∧ t = 40 :: n ++ c :: u
    · obtain ⟨n, c, u, hn, rfl | rfl, e⟩ := q
      · rw [h1 n u hn e, k1 n u hn e]
      · have hb : Blank_ (u.takeWhile UnicodeObj.isSpace) := fun c hc => Pdb.mem_takeWhile hc
        have hd : ∀ u : T, Begun (u.dropWhile UnicodeObj.isSpace) := fun u c hc => by have := List.head?_dropWhile_not (p := UnicodeObj.isSpace) (l := u); rw [hc] at this; simpa using this
        have e2 : t = 40 :: n ++ 44 :: u.takeWhile UnicodeObj.isSpace ++ u.dropWhile UnicodeObj.isSpace := by rw [e]; simp
        have a := h2 n _ _ hn hb (hd u) e2; have b := k2 n _ _ hn hb (hd u) e2
        by_cases p1 : ∃ v, u.dropWhile UnicodeObj.isSpace = 47 :: 41 :: v
        · obtain ⟨v, p⟩ := p1; rw [a.1 v p, b.1 v p]
        · by_cases p2 : ∃ v, u.dropWhile UnicodeObj.isSpace = 47 :: 44 :: v
          · obtain ⟨v, p⟩ := p2
            have p' : u.dropWhile UnicodeObj.isSpace = 47 :: 44 :: v.takeWhile UnicodeObj.isSpace ++ v.dropWhile UnicodeObj.isSpace := by rw [p]; simp
            rw [a.2.1 _ _ (fun c hc => Pdb.mem_takeWhile hc) (hd v) p', b.2.1 _ _ (fun c hc => Pdb.mem_takeWhile hc) (hd v) p']
          · rw [a.2.2 (fun v p => p1 ⟨v, p⟩) fun v p => p2 ⟨v, p⟩, b.2.2 (fun v p => p1 ⟨v, p⟩) fun v p => p2 ⟨v, p⟩]
    · have n : ∀ n c u, Word n → c = 41 ∨ c = 44 → t ≠ 40 :: n ++ c :: u := fun n c u h1 h2 h3 => q ⟨n, c, u, h1, h2, h3⟩
      rw [h3 n, k3 n]
  · rintro rfl; exact unbind_law t
def Length {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : Int → S → Prop) : Prop := (∀ t, v = .str t → K t.length s) ∧
  ((∀ t, v ≠ .str t) → (plain v = true → y = (.error (noLen v), s)) ∧ (¬plain v = true → On (w.ask "len" [v] s) y fun n s => IsNumber n s y fun n => K n s))
theorem length_iff {β : Type} {v w s} {y : R β} {K} {k : Int → S → R β} (h : ∀ n s, K n s ↔ y = k n s) : Length v w s y K ↔ y = Then (lenM v w s) k := by
  by_cases q : ∃ t, v = .str t
  · obtain ⟨t, rfl⟩ := q; exact ⟨fun l => (h _ _).1 (l.1 t rfl), fun l => ⟨fun _ p => (by cases p; exact (h _ _).2 l), fun n => absurd rfl (n t)⟩⟩
  · have n : ∀ t, v ≠ .str t := fun t p => q ⟨t, p⟩
    have e : lenM v = if plain v = true then raise (noLen v) else (do number (← call "len" [v]) : M Int) := by cases v <;> first | exact absurd rfl (n _) | rfl
    rw [e, ite_run, then_ite, bind_run, then_then]
    have z := if_iff (c := plain v = true) (y := y) (A := y = (.error (noLen v), s)) Iff.rfl (on_iff (r := w.ask "len" [v] s) (K := fun n s => IsNumber n s y fun n => K n s) (k := fun a s => Then (number a w s) k) fun _ _ => isNumber_iff fun _ => h _ _)
    exact ⟨fun l => z.1 (l.2 n), fun l => ⟨fun t p => absurd p (n t), fun _ => z.2 l⟩⟩
/-- `($` at the start becomes `(`. -/
def NoDollar (t r : T) : Prop := (∀ u, t = cs "($" ++ u → r = 40 :: u) ∧ ((¬∃ u, t = cs "($" ++ u) → r = t)
theorem noDollar_iff {t r} : NoDollar t r ↔ r = if t.take 2 = cs "($" then 40 :: t.drop 2 else t := by
  by_cases h : t.take 2 = cs "($"
  · rw [if_pos h]
    have e : t = cs "($" ++ t.drop 2 := by rw [← h, List.take_append_drop]
    exact ⟨fun l => l.1 _ e, fun l => ⟨fun u q => by rw [l, q]; rfl, fun n => absurd ⟨_, e⟩ n⟩⟩
  · rw [if_neg h]; exact ⟨fun l => l.2 fun ⟨u, q⟩ => h (by rw [q]; rfl), fun l => ⟨fun u q => absurd (by rw [q]; rfl) h, fun _ => l⟩⟩
def ArgTextAt (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "getattr" [o, .str (cs "__text_signature__"), .none] s) y fun a s =>
  (a.truth = true → IsText a s y fun t => ∀ u, NoDollar t u → On (w.ask "getattr" [o, .str (cs "__self__"), .none] s) y fun m s => (m = .none → y = (.ok (.str u), s)) ∧ (¬m = .none → ∀ v, Unbound u v → y = (.ok (.str v), s))) ∧ (¬a.truth = true → y = (.ok a, s))
theorem argText_iff {o w s y} : ArgTextAt o w s y ↔ y = argText o w s := by
  unfold argText ArgTextAt; simp only [bind_run, ite_run, ask_run, the_iff fun _ => noDollar_iff, the_iff fun _ => unbound_iff]
  exact on_iff fun _ _ => if_iff (isText_iff fun _ => on_iff fun _ _ => if_iff Iff.rfl Iff.rfl) Iff.rfl
/-- The signature is written in 80 characters less those of the name, that of a lambda in one line; for a ValueError or TypeError on the way the `__text_signature__` is taken. -/
def ArgSpecAt (o : V) (w : World) (s : S) (y : R V) : Prop := Tried (fun x : R V => On (w.ask "inspect.signature" [o] s [(cs "annotation_format", .meth (cs "Format.STRING"))]) x fun g s =>
    (g.truth = true → On (w.ask "getattr" [o, .str (cs "__name__"), .str []] s) x fun name s =>
      let Out (width : V) (s : S) : Prop := x = w.ask "signature.format" [g] s [(cs "max_width", width), (cs "quote_annotation_strings", .bool false)]
      (name = .str (cs "<lambda>") → Out .none s) ∧ (¬name = .str (cs "<lambda>") → Length name w s x fun n s => Out (.int (80 - n)) s)) ∧ (¬g.truth = true → x = (.ok .none, s)))
  ["ValueError", "TypeError"] y (fun _ s => ArgTextAt o w s y) fun v s => y = (.ok v, s)
theorem argSpec_iff {o w s y} : ArgSpecAt o w s y ↔ y = argSpec o w s := by
  unfold argSpec; simp only [try_else, bind_run, ite_run, ask_run, then_ite, then_then, pure_run, then_ok]
  exact tried_iff (fun _ => on_iff fun _ _ => if_iff (on_iff fun _ _ => if_iff Iff.rfl (length_iff fun _ _ => Iff.rfl)) Iff.rfl) (fun _ _ => argText_iff) fun _ _ => Iff.rfl

/-! ### classname, parentname (:171-189) -/
def plusX (v : V) : X := typeX (cs "unsupported operand type(s) for +: '" ++ (typeName v ++ cs "' and 'str'"))
/-- `m + '.' + name` -/
def qualify (m name : V) : M V := do concatM ((← textOr m plusX) ++ [46]) name
def className (o modname : V) : M V := do
  let name ← readP o "__name__"
  if (← neM (← readP o "__module__") modname).truth = true then qualify (← readP o "__module__") name else return name
/-- What stands before the last dot, nothing without one -/
def beforeDot (t : T) : T := joinC 46 (splitC 46 t).dropLast
def parentName (o modname : V) : M V := do
  let q ← textOr (← readP o "__qualname__") noIn
  if 46 ∈ q then
    let name := beforeDot (← asText (← readP o "__qualname__") "rpartition")
    if (← neM (← readP o "__module__") modname).truth = true then
      if (← readP o "__module__") = .none then return .str name else qualify (← readP o "__module__") (.str name)
    else return .str name
  else if (← neM (← readP o "__module__") modname).truth = true then readP o "__module__" else return .none
def Qualified (m name : V) (w : World) (s : S) (y : R V) : Prop := TextOr m plusX s y fun t => ConcatAt (t ++ [46]) name w s y
theorem qualify_iff {m n w s y} : Qualified m n w s y ↔ y = qualify m n w s := by unfold qualify; rw [bind_run]; exact textOr_iff fun _ => concat_iff
def ClassNameAt (o modname : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "__name__" w s y fun name s => ReadP o "__module__" w s y fun m s => Differs m modname w s y fun b s =>
  (b.truth = true → ReadP o "__module__" w s y fun m s => Qualified m name w s y) ∧ (¬b.truth = true → y = (.ok name, s))
theorem className_iff {o m w s y} : ClassNameAt o m w s y ↔ y = className o m w s := by
  unfold className; simp only [bind_run, ite_run]
  exact readP_iff fun _ _ => readP_iff fun _ _ => differs_iff fun _ _ => if_iff (readP_iff fun _ _ => qualify_iff) Iff.rfl
def BeforeDot (t r : T) : Prop := (∀ a b, t = a ++ 46 :: b → ¬46 ∈ b → r = a) ∧ (¬46 ∈ t → r = [])
theorem joinC_snoc {c : Nat} : ∀ {i : List T} {x : T}, i ≠ [] → joinC c (i ++ [x]) = joinC c i ++ c :: x
  | [], _, h => absurd rfl h
  | [a], x, _ => rfl
  | a :: b :: i, x, _ => by
    show a ++ c :: joinC c (b :: i ++ [x]) = (a ++ c :: joinC c (b :: i)) ++ c :: x
    rw [joinC_snoc (by simp)]; simp
theorem beforeDot_iff {t r} : BeforeDot t r ↔ r = beforeDot t := by
  have hp := (parts_iff.2 rfl : Parts 46 t (splitC 46 t))
  have none_ : ¬46 ∈ t → beforeDot t = [] := fun h => by
    have q : Parts 46 t [t] := ⟨by simp, fun l hl => by rw [List.mem_singleton.1 hl]; exact h, rfl⟩
    have : splitC 46 t = [t] := (parts_iff.1 q).symm
    unfold beforeDot; rw [this]; rfl
  have some_ : ∀ a b, t = a ++ 46 :: b → ¬46 ∈ b → beforeDot t = a := fun a b e hb => by
    have pa := (parts_iff.2 rfl : Parts 46 a (splitC 46 a))
    have : splitC 46 t = splitC 46 a ++ [b] := (parts_iff.1 ⟨by simp, fun l hl => by
      rcases List.mem_append.1 hl with h | h
      · exact pa.2.1 l h
      · rw [List.mem_singleton.1 h]; exact hb, by rw [joinC_snoc pa.1, ← pa.2.2]; exact e⟩).symm
    unfold beforeDot; rw [this, List.dropLast_concat]; exact pa.2.2.symm
  constructor
  · intro ⟨h1, h2⟩
    by_cases q : 46 ∈ t
    · obtain ⟨a, b, e, hb⟩ : ∃ a b, t = a ++ 46 :: b ∧ ¬46 ∈ b := by
        obtain ⟨u, v, e, hu⟩ := List.eq_append_cons_of_mem (List.mem_reverse.2 q)
        exact ⟨v.reverse, u.reverse, by rw [← List.reverse_reverse t, e]; simp, fun h => hu (List.mem_reverse.1 h)⟩
      rw [h1 a b e hb, some_ a b e hb]
    · rw [h2 q, none_ q]
  · rintro rfl; exact ⟨some_, none_⟩
/-- For a name with a dot: what stands before the last one, behind the module when this is another one and not None. For a name without: the module when it is another one, else None. -/
def ParentNameAt (o modname : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "__qualname__" w s y fun q s => TextOr q noIn s y fun q =>
  (46 ∈ q → ReadP o "__qualname__" w s y fun q s => AsText q "rpartition" s y fun q => ∀ name, BeforeDot q name → ReadP o "__module__" w s y fun m s => Differs m modname w s y fun b s =>
    (b.truth = true → ReadP o "__module__" w s y fun m s => (m = .none → y = (.ok (.str name), s)) ∧ (¬m = .none → ReadP o "__module__" w s y fun m s => Qualified m (.str name) w s y)) ∧ (¬b.truth = true → y = (.ok (.str name), s))) ∧
  (¬46 ∈ q → ReadP o "__module__" w s y fun m s => Differs m modname w s y fun b s => (b.truth = true → ReadP o "__module__" w s y fun m s => y = (.ok m, s)) ∧ (¬b.truth = true → y = (.ok .none, s)))
theorem parentName_iff {o m w s y} : ParentNameAt o m w s y ↔ y = parentName o m w s := by
  unfold parentName ParentNameAt; simp only [bind_run, ite_run, the_iff fun _ => beforeDot_iff]
  exact readP_iff fun _ _ => textOr_iff fun _ => if_iff (readP_iff fun _ _ => asText_iff fun _ => readP_iff fun _ _ => differs_iff fun _ _ => if_iff (readP_iff fun _ _ => if_iff Iff.rfl (readP_iff fun _ _ => qualify_iff)) Iff.rfl)
    (readP_iff fun _ _ => differs_iff fun _ _ => if_iff readP_run Iff.rfl)

/-! ### replace, cram, stripid (:197-216) -/
/-- The text before the first p and the one behind it -/
def firstOf (p : T) : T → Option (T × T)
  | [] => if p = [] then some ([], []) else none
  | c :: r => if p <+: c :: r then some ([], (c :: r).drop p.length) else (firstOf p r).map fun x => (c :: x.1, x.2)
def splitS (p : T) : Nat → T → List T
  | 0, t => [t]
  | n + 1, t => match firstOf p t with | none => [t] | some (a, b) => a :: splitS p n b
def joinS (p : T) : List T → T | [] => [] | [l] => l | l :: r => l ++ (p ++ joinS p r)
/-- The places of p in t from the left, without overlap -/
def Split (p : T) : T → List T → Prop
  | _, [] => False
  | t, [a] => a = t ∧ ¬p <:+: t
  | t, a :: b :: l => ∃ r, t = a ++ (p ++ r) ∧ ¬p <:+: (a ++ p).dropLast ∧ Split p r (b :: l)
def tupleX : X := builtinX "IndexError" ["LookupError"] (cs "tuple index out of range")
def noSep (v : V) : X := typeX (cs "must be str or None, not " ++ typeName v)
def splitV (t : T) (p : V) : M (List T) := match p with
  | .none => return wordsOf (t.length + 1) t
  | .str [] => raise (valueX (cs "empty separator"))
  | .str p => return splitS p t.length t
  | p => if plain p = true then raise (noSep p) else raise badShape
def replaceM : V → List V → M V
  | t, [] => return t
  | _, [_] => raise tupleX
  | t, a :: b :: l => do
    let b ← asText b "join"
    let ps ← splitV (← asText t "split") a
    replaceM (.str (joinS b ps)) l
theorem firstOf_none {p : T} (hp : p ≠ []) : ∀ t, firstOf p t = none ↔ ¬p <:+: t
  | [] => by simp [firstOf, hp, List.infix_nil]
  | c :: r => by
    unfold firstOf
    by_cases h : p <+: c :: r
    · rw [if_pos h]; exact ⟨fun q => (by cases q), fun q => absurd h.isInfix q⟩
    · rw [if_neg h, Option.map_eq_none_iff, firstOf_none hp r, List.infix_cons_iff]; exact ⟨fun q x => x.elim h q, fun q x => q (.inr x)⟩
theorem firstOf_some {p : T} (hp : p ≠ []) : ∀ t a b, firstOf p t = some (a, b) ↔ t = a ++ (p ++ b) ∧ ¬p <:+: (a ++ p).dropLast
  | [], a, b => by unfold firstOf; rw [if_neg hp]; exact ⟨fun q => (by cases q), fun q => by have := congrArg List.length q.1; simp at this; exact absurd (List.length_eq_zero_iff.1 (by omega)) hp⟩
  | c :: r, a, b => by
    have short : ¬p <:+: p.dropLast := fun h => by have := h.length_le; rw [List.length_dropLast] at this; have := List.length_pos_iff.2 hp; omega
    unfold firstOf
    by_cases h : p <+: c :: r
    · rw [if_pos h]
      obtain ⟨u, hu⟩ := h
      rw [← hu, List.drop_left]
      constructor
      · intro q; cases q; exact ⟨rfl, short⟩
      · rintro ⟨e, n⟩
        cases a with
        | nil => rw [List.nil_append, List.append_cancel_left_eq] at e; rw [e]
        | cons d a =>
          exfalso; apply n
          rw [List.dropLast_append_of_ne_nil hp]
          have : p <+: d :: a ++ p.dropLast := List.prefix_of_prefix_length_le ⟨u, e⟩ ⟨p.getLast hp :: b, by rw [List.append_assoc, ← List.singleton_append (l := b), ← List.append_assoc p.dropLast, List.dropLast_concat_getLast]⟩ (by
            simp; have := List.length_pos_iff.2 hp; omega)
          exact this.isInfix
    · rw [if_neg h, Option.map_eq_some_iff]
      constructor
      · rintro ⟨⟨a', b'⟩, q, e⟩
        cases e
        obtain ⟨e1, n⟩ := (firstOf_some hp r a' b').1 q
        refine ⟨by rw [e1]; rfl, fun x => ?_⟩
        rw [List.dropLast_append_of_ne_nil hp, List.cons_append, List.infix_cons_iff] at x
        rw [List.dropLast_append_of_ne_nil hp] at n
        rcases x with x | x
        · apply h; rw [e1]; refine x.trans ?_
          have e3 : c :: (a' ++ (p ++ b')) = (c :: (a' ++ p.dropLast)) ++ (p.getLast hp :: b') := by
            conv => lhs; rw [← List.dropLast_concat_getLast hp]
            simp
          rw [e3]; exact List.prefix_append _ _
        · exact n x
      · rintro ⟨e, n⟩
        cases a with
        | nil => exact absurd ⟨b, e.symm⟩ h
        | cons d a =>
          rw [List.cons_append] at e; injection e with e1 e2; subst e1
          refine ⟨(a, b), (firstOf_some hp r a b).2 ⟨e2, fun x => n ?_⟩, rfl⟩
          rw [List.dropLast_append_of_ne_nil hp] at x ⊢; rw [List.cons_append]; exact List.infix_cons_iff.2 (.inr x)
theorem splitS_iff {p : T} (hp : p ≠ []) : ∀ n t, t.length ≤ n → ∀ ls, Split p t ls ↔ ls = splitS p n t := by
  intro n
  induction n with
  | zero =>
    intro t ht ls
    have : t = [] := List.length_eq_zero_iff.1 (by omega)
    subst this
    match ls with
    | [] => simp [Split, splitS]
    | [a] => simp [Split, splitS, List.infix_nil, hp]
    | a :: b :: l => simp [Split, splitS, hp]
  | succ n ih =>
    intro t ht ls
    unfold splitS
    cases h : firstOf p t with
    | none =>
      have k := (firstOf_none hp t).1 h
      match ls with
      | [] => simp [Split]
      | [a] => simp [Split, k]
      | a :: b :: l => simp only [Split, List.cons.injEq, reduceCtorEq, and_false, iff_false]; rintro ⟨r, e, _⟩; exact k ⟨a, r, by rw [e]; simp⟩
    | some x =>
      obtain ⟨a, b⟩ := x
      have k := (firstOf_some hp t a b).1 h
      have hl : b.length ≤ n := by have := congrArg List.length k.1; simp at this; have := List.length_pos_iff.2 hp; omega
      have ne : splitS p n b ≠ [] := by cases n <;> simp [splitS]; split <;> simp
      match ls with
      | [] => simp [Split]
      | [a'] => simp only [Split]; exact ⟨fun ⟨_, q⟩ => absurd ⟨a, b, by rw [k.1]; simp⟩ q, fun q => by simp at q; exact absurd q.2 ne⟩
      | a' :: b' :: l =>
        simp only [Split]
        constructor
        · rintro ⟨r, e, n1, hs⟩
          have := (firstOf_some hp t a' r).2 ⟨e, n1⟩; rw [h] at this; cases this
          rw [(ih _ hl _).1 hs]
        · intro q; simp only [List.cons.injEq] at q; obtain ⟨rfl, q⟩ := q; exact ⟨b, k.1, k.2, (ih b hl _).2 q⟩
/-- The pieces of `t.split(p)`: the words for None -/
def Pieces (t : T) (p : V) (s : S) (y : R V) (K : List T → Prop) : Prop :=
  (p = .none → ∀ ls, Words ls t → K ls) ∧ (p ≠ .none → TextOr p noSep s y fun p => (p = [] → y = (.error (builtinX "ValueError" [] (cs "empty separator")), s)) ∧ (p ≠ [] → ∀ ls, Split p t ls → K ls))
/-- Pair by pair: the pieces between the first are put together with the second. A single one that is left is an IndexError. -/
def ReplaceAt (y : R V) (s : S) : V → List V → Prop
  | t, [] => y = (.ok t, s)
  | _, [_] => y = (.error (builtinX "IndexError" ["LookupError"] (cs "tuple index out of range")), s)
  | t, a :: b :: l => AsText b "join" s y fun b => AsText t "split" s y fun t => Pieces t a s y fun ls => ReplaceAt y s (.str (joinS b ls)) l
theorem pieces_iff {t p} {s : S} {y : R V} {w} {K : List T → Prop} {k : List T → S → R V} (h : ∀ l, K l ↔ y = k l s) : Pieces t p s y K ↔ y = Then (splitV t p w s) k := by
  unfold Pieces
  by_cases hn : p = .none
  · subst hn; simp only [the_iff (words_iff _ t (Nat.lt_succ_self _)), ne_eq, not_true_eq_false, false_implies, and_true, true_implies]; exact h _
  · simp only [hn, false_implies, true_and, ne_eq, not_false_eq_true, true_implies]
    have e : splitV t p = (do let p ← textOr p noSep; if p = [] then raise (valueX (cs "empty separator")) else return splitS p t.length t) := by
      cases p with
      | none => exact absurd rfl hn
      | str p => cases p <;> rfl
      | bool b => rfl
      | int b => rfl
      | _ => rfl
    rw [e, bind_run, then_then]
    refine textOr_iff fun p => ?_
    rw [ite_run, then_ite]
    exact if_iff2 (fun _ => Iff.rfl) fun q => by rw [the_iff (splitS_iff q _ t (Nat.le_refl _))]; exact h _
theorem replace_iff {y s w} : ∀ l t, ReplaceAt y s t l ↔ y = replaceM t l w s
  | [], _ => Iff.rfl
  | [_], _ => Iff.rfl
  | a :: b :: l, t => by
    unfold ReplaceAt replaceM; simp only [bind_run]
    exact asText_iff fun _ => asText_iff fun _ => pieces_iff fun _ => replace_iff l _
def cramT (t : T) (n : Int) : T :=
  if (t.length : Int) > n then
    let pre := max 0 ((n - 3) / 2)
    let post := max 0 (n - 3 - pre)
    t.take pre.toNat ++ (cs "..." ++ t.drop (t.length - post.toNat))
  else t
def lessX (v : V) : X := typeX (cs "'>' not supported between instances of 'int' and '" ++ (typeName v ++ cs "'"))
def cram (t maxlen : V) : M V := do
  let t ← textOr t noLen
  match numOf maxlen with
  | some n => return .str (cramT t n)
  | none => if plain maxlen = true then raise (lessX maxlen) else raise badShape
/-- A text that is too long keeps its start and its end around three dots: n in all for n from 3 on, the end being longer by one when it does not divide; only the dots for a smaller n. -/
def CramT (t : T) (n : Int) (r : T) : Prop := ((t.length : Int) ≤ n → r = t) ∧ (n < t.length → (n < 3 → r = cs "...") ∧ (3 ≤ n → ∃ a m b, t = a ++ (m ++ b) ∧ r = a ++ (cs "..." ++ b) ∧ (r.length : Int) = n ∧ (b.length = a.length ∨ b.length = a.length + 1)))
theorem cramT_iff {t n r} : CramT t n r ↔ r = cramT t n := by
  unfold CramT cramT
  by_cases h : (t.length : Int) > n
  · rw [if_pos h]
    by_cases q : n < 3
    · have e1 : max 0 ((n - 3) / 2) = 0 := by omega
      have e2 : max 0 (n - 3 - 0) = 0 := by omega
      simp only [e1, e2, Int.toNat_zero, List.take_zero, List.nil_append, Nat.sub_zero, List.drop_length, List.append_nil]
      exact ⟨fun l => (l.2 h).1 q, fun l => ⟨fun x => by omega, fun _ => ⟨fun _ => l, fun x => by omega⟩⟩⟩
    · obtain ⟨p, hp⟩ : ∃ p : Nat, max 0 ((n - 3) / 2) = p := ⟨((n - 3) / 2).toNat, by omega⟩
      obtain ⟨z, hz⟩ : ∃ z : Nat, max 0 (n - 3 - (p : Int)) = z := ⟨(n - 3 - p).toNat, by omega⟩
      simp only [hp, hz, Int.toNat_natCast]
      have b1 : p + z + 3 = n.toNat := by omega
      have b2 : z = p ∨ z = p + 1 := by omega
      have b3 : p + z + 3 < t.length := by omega
      have key : ∀ A B R : Nat, (R : Int) = n → R = A + 3 + B → (B = A ∨ B = A + 1) → A = p ∧ B = z := by intro A B R _ _ _; omega
      constructor
      · intro l
        obtain ⟨a, m, b, e, er, el, eb⟩ := (l.2 h).2 (by omega)
        have hr : r.length = a.length + 3 + b.length := by rw [er, List.length_append, List.length_append, Nat.add_assoc]; rfl
        have := key _ _ _ el hr eb
        have ha : t.take p = a := by rw [e, ← this.1]; exact List.take_left
        have hb : t.drop (t.length - z) = b := by
          have e2 : t = (a ++ m) ++ b := by rw [e, List.append_assoc]
          have : t.length - z = (a ++ m).length := by have e3 := congrArg List.length e2; rw [List.length_append] at e3; rw [← this.2]; exact Nat.sub_eq_of_eq_add e3
          rw [this]; conv => lhs; rw [e2]
          exact List.drop_left
        rw [er, ha, hb]
      · rintro rfl
        refine ⟨fun x => by omega, fun _ => ⟨fun x => by omega, fun _ => ⟨t.take p, (t.drop p).take (t.length - z - p), t.drop (t.length - z), ?_, rfl, ?_, ?_⟩⟩⟩
        · have : t.drop (t.length - z) = (t.drop p).drop (t.length - z - p) := by rw [List.drop_drop]; congr 1; omega
          rw [this, List.take_append_drop, List.take_append_drop]
        · simp [cs]; omega
        · simp; omega
  · rw [if_neg h]; exact ⟨fun l => l.1 (by omega), fun l => ⟨fun _ => l, fun x => by omega⟩⟩
def CramAt (t maxlen : V) (s : S) (y : R V) : Prop := TextOr t noLen s y fun t => (∀ n, numOf maxlen = some n → ∀ r, CramT t n r → y = (.ok (.str r), s)) ∧
  (numOf maxlen = none → (plain maxlen = true → y = (.error (typeX (cs "'>' not supported between instances of 'int' and '" ++ (typeName maxlen ++ cs "'"))), s)) ∧ (¬plain maxlen = true → y = (.error badShape, s)))
theorem cram_iff {t n w s y} : CramAt t n s y ↔ y = cram t n w s := by
  unfold cram CramAt; simp only [bind_run, the_iff fun _ => cramT_iff]
  refine textOr_iff fun t => ?_
  cases h : numOf n with
  | some i => simp only [Option.some.injEq, forall_eq', reduceCtorEq, false_implies, and_true]; exact Iff.rfl
  | none => simp only [reduceCtorEq, false_implies, implies_true, true_and, true_implies, ite_run]; exact if_iff Iff.rfl Iff.rfl
def hexD (c : Nat) : Bool := decide (48 ≤ c ∧ c ≤ 57) || decide (65 ≤ c ∧ c ≤ 70) || decide (97 ≤ c ∧ c ≤ 102)
/-- u, which stands backwards, begins with the hexadecimal digits, the x0 and the ta of ` at 0x...`; what is before them -/
def beforeId (u : T) : Option T :=
  let h := u.takeWhile hexD
  let r := u.dropWhile hexD
  -- the 0 of 0x is a digit too, but an x stands between
  if 6 ≤ h.length ∧ h.length ≤ 16 then match r with
    | x :: 48 :: 32 :: t :: a :: 32 :: p => if (x = 120 ∨ x = 88) ∧ (t = 116 ∨ t = 84) ∧ (a = 97 ∨ a = 65) then some p else none
    | _ => none
  else none
def stripBody (t : T) : Option (T × T) :=
  let u := t.reverse
  let g := u.takeWhile (· == 62)
  if g = [] then none else (beforeId (u.dropWhile (· == 62))).map fun p => (p.reverse, g)
def stripT (t : T) : T := match stripBody t with
  | some (p, g) => p ++ g
  | none => if t.getLast? = some 10 then match stripBody t.dropLast with | some (p, g) => p ++ g ++ [10] | none => t else t
def noStr (v : V) : X := typeX (cs "expected string or bytes-like object, got '" ++ (typeName v ++ cs "'"))
def stripId (v : V) : M V := do return .str (stripT (← textOr v noStr))
/-- a is ` at 0x` in small or large letters. -/
def AtHex (a : T) : Prop := ∃ x t z, a = [32, z, t, 32, 48, x] ∧ (x = 120 ∨ x = 88) ∧ (t = 116 ∨ t = 84) ∧ (z = 97 ∨ z = 65)
/-- t is p, ` at 0x`, 6 to 16 hexadecimal digits, g, which is one or more >, and at most one line end. -/
def HasId (t p g e : T) : Prop := ∃ a h, t = p ++ (a ++ (h ++ (g ++ e))) ∧ AtHex a ∧ 6 ≤ h.length ∧ h.length ≤ 16 ∧ (∀ c ∈ h, hexD c = true) ∧ g ≠ [] ∧ (∀ c ∈ g, c = 62) ∧ (e = [] ∨ e = [10])
def StripT (t r : T) : Prop := (∀ p g e, HasId t p g e → r = p ++ (g ++ e)) ∧ ((¬∃ p g e, HasId t p g e) → r = t)
theorem beforeId_iff {u p} : beforeId u = some p ↔ ∃ h a, u = h ++ (a.reverse ++ p) ∧ AtHex a ∧ 6 ≤ h.length ∧ h.length ≤ 16 ∧ ∀ c ∈ h, hexD c = true := by
  constructor
  · intro q; unfold beforeId at q
    simp only at q
    split at q
    · rename_i hl
      split at q
      · rename_i x t a p' e
        split at q
        · rename_i hh; cases q
          refine ⟨u.takeWhile hexD, [32, a, t, 32, 48, x], ?_, ⟨x, t, a, rfl, hh.1, hh.2.1, hh.2.2⟩, hl.1, hl.2, fun c hc => Pdb.mem_takeWhile hc⟩
          conv => lhs; rw [← List.takeWhile_append_dropWhile (p := hexD) (l := u), e]
          rfl
        · cases q
      · cases q
    · cases q
  · rintro ⟨h, _, rfl, ⟨x, t, z, rfl, hx, ht, hz⟩, h1, h2, h3⟩
    have cut := takeWhile_stop (p := hexD) (w := h) (r := x :: 48 :: 32 :: t :: z :: 32 :: p) h3 fun c hc => by cases hc; rcases hx with rfl | rfl <;> decide
    unfold beforeId
    have e : h ++ ([32, z, t, 32, 48, x].reverse ++ p) = h ++ (x :: 48 :: 32 :: t :: z :: 32 :: p) := rfl
    simp only [e, cut.1, cut.2, h1, h2, and_self, if_true, hx, ht, hz]
theorem stripBody_iff {t p g} : stripBody t = some (p, g) ↔ HasId t p g [] := by
  constructor
  · intro q; unfold stripBody at q; simp only at q
    split at q
    · cases q
    · rename_i hg
      obtain ⟨p', q1, q2⟩ := Option.map_eq_some_iff.1 q
      cases q2
      obtain ⟨h, a, e, ha, h1, h2, h3⟩ := beforeId_iff.1 q1
      have gs : ∀ c ∈ t.reverse.takeWhile (· == 62), c = 62 := fun c hc => by simpa using Pdb.mem_takeWhile hc
      have gr : (t.reverse.takeWhile (· == 62)).reverse = t.reverse.takeWhile (· == 62) := by rw [List.eq_replicate_of_mem gs, List.reverse_replicate]
      refine ⟨a, h.reverse, ?_, ha, by simpa using h1, by simpa using h2, fun c hc => h3 c (List.mem_reverse.1 hc), hg, gs, .inl rfl⟩
      rw [← List.reverse_reverse t]
      conv => lhs; rw [← List.takeWhile_append_dropWhile (p := (· == 62)) (l := t.reverse), e]
      simp only [List.reverse_append, List.reverse_reverse, gr, List.append_nil, List.append_assoc]
  · rintro ⟨a, h, rfl, ha, h1, h2, h3, hg, gs, -⟩
    have gr : g.reverse = g := by rw [List.eq_replicate_of_mem gs, List.reverse_replicate]
    have hne : h ≠ [] := by rintro rfl; simp at h1
    have e : (p ++ (a ++ (h ++ (g ++ [])))).reverse = g ++ (h.reverse ++ (a.reverse ++ p.reverse)) := by simp [gr]
    have cut := takeWhile_stop (p := (· == 62)) (w := g) (r := h.reverse ++ (a.reverse ++ p.reverse)) (fun c hc => by simp [gs c hc]) fun c hc => by
      rw [List.head?_append, List.head?_reverse, List.getLast?_eq_some_getLast hne] at hc; cases hc
      have := h3 _ (List.getLast_mem hne); cases k : h.getLast hne == 62 with
      | false => rfl
      | true => rw [beq_iff_eq.1 k] at this; revert this; decide
    unfold stripBody; simp only [e, cut.1, cut.2, hg, if_false]
    rw [beforeId_iff.2 ⟨h.reverse, a, rfl, ha, by simpa using h1, by simpa using h2, fun c hc => h3 c (List.mem_reverse.1 hc)⟩]; simp
theorem hasId_end {t p g} : HasId t p g [10] ↔ ∃ u, t = u ++ [10] ∧ HasId u p g [] := by
  constructor
  · rintro ⟨a, h, rfl, r⟩; exact ⟨p ++ (a ++ (h ++ (g ++ []))), by simp, a, h, rfl, r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, .inl rfl⟩
  · rintro ⟨_, rfl, a, h, rfl, r⟩; exact ⟨a, h, by simp, r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, .inr rfl⟩
theorem stripT_law (t : T) : StripT t (stripT t) := by
  have ends : ∀ {p g u : T}, HasId (u ++ [10]) p g [] → False := fun {p g u} ⟨a, h, e, _, _, _, _, hg, gs, _⟩ => by
    have := congrArg List.getLast? e
    rw [List.append_nil, List.getLast?_concat, ← List.append_assoc, ← List.append_assoc, List.getLast?_append, List.getLast?_eq_some_getLast hg] at this
    have k := gs _ (List.getLast_mem hg); simp [k] at this
  constructor
  · intro p g e hh
    have he : e = [] ∨ e = [10] := by obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := hh; exact h
    rcases he with rfl | rfl
    · unfold stripT; rw [stripBody_iff.2 hh, List.append_nil]
    · obtain ⟨u, rfl, hu⟩ := hasId_end.1 hh
      have n : stripBody (u ++ [10]) = none := by
        cases k : stripBody (u ++ [10]) with
        | none => rfl
        | some x => exact (ends (stripBody_iff.1 k)).elim
      unfold stripT; rw [n]; simp only [List.getLast?_concat, if_true, List.dropLast_concat, stripBody_iff.2 hu, List.append_assoc]
  · intro n
    unfold stripT
    cases k : stripBody t with
    | some x => exact absurd ⟨x.1, x.2, [], stripBody_iff.1 k⟩ n
    | none =>
      simp only
      split
      · rename_i hl
        obtain ⟨u, rfl⟩ := List.getLast?_eq_some_iff.1 hl
        rw [List.dropLast_concat]
        cases k : stripBody u with
        | some x => exact absurd ⟨x.1, x.2, [10], hasId_end.2 ⟨u, rfl, stripBody_iff.1 k⟩⟩ n
        | none => rfl
      · rfl
theorem stripT_iff {t r} : StripT t r ↔ r = stripT t := by
  constructor
  · intro ⟨h1, h2⟩
    obtain ⟨k1, k2⟩ := stripT_law t
    by_cases q : ∃ p g e, HasId t p g e
    · obtain ⟨p, g, e, h⟩ := q; rw [h1 p g e h, k1 p g e h]
    · rw [h2 q, k2 q]
  · rintro rfl; exact stripT_law t
def StripIdAt (v : V) (s : S) (y : R V) : Prop := TextOr v noStr s y fun t => ∀ r, StripT t r → y = (.ok (.str r), s)
theorem stripId_iff {v w s y} : StripIdAt v s y ↔ y = stripId v w s := by
  unfold stripId StripIdAt; simp only [bind_run, the_iff fun _ => stripT_iff]; exact textOr_iff fun _ => Iff.rfl
end PyLean.TextLibs.Pdb.Out.Dt.Pd
