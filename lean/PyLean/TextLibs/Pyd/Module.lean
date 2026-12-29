import PyLean.TextLibs.Pyd.Markup
import PyLean.TextLibs.Ut.Nums

/-! Lib/pydoc.py: HTMLDoc.docmodule (:791-908) and HTMLDoc.index (:1176-1189), with their laws. The other functions of the module and the methods of self are calls; those of self give texts. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### Loops and dicts -/
/-- `for x in l: a = f(x, a)` -/
def fold {A B : Type} (f : B → A → M A) : List B → A → M A
  | [], a => return a
  | x :: l, a => do fold f l (← f x a)
def Fold {A B : Type} (P : B → A → S → (A → S → Prop) → Prop) (K : A → S → Prop) : List B → A → S → Prop
  | [], a, s => K a s
  | x :: l, a, s => P x a s fun a s => Fold P K l a s
theorem fold_iff {A B : Type} {P : B → A → S → (A → S → Prop) → Prop} {f : B → A → M A} {w} {y : R V} {K} {k : A → S → R V}
    (hP : ∀ x a s (K : A → S → Prop) (k : A → S → R V), (∀ a s, K a s ↔ y = k a s) → (P x a s K ↔ y = Then (f x a w s) k)) (hk : ∀ a s, K a s ↔ y = k a s) : ∀ l a s, Fold P K l a s ↔ y = Then (fold f l a w s) k
  | [], a, s => hk a s
  | x :: l, a, s => by unfold Fold fold; simp only [bind_run, then_then]; exact hP _ _ _ _ _ fun _ _ => fold_iff hP hk l _ _
abbrev D := List (V × V)
/-- Numbers of one value are one key, 1, 1.0 and True too, and so are tuples of the same members; objects when they are identical. -/
def sameKey (a b : V) : Bool := Ut.keyEq a b
def putD : D → V → V → D
  | [], k, v => [(k, v)]
  | p :: d, k, v => if sameKey p.1 k = true then (p.1, v) :: d else p :: putD d k v
def D.val (d : D) : V := .dict (V.list (d.map fun p => V.list [p.1, p.2]))
def hasKey (d : D) (k : V) : Bool := d.any fun p => sameKey p.1 k
/-- A key that is there keeps its place and gets the value; a new one goes to the end. -/
def PutD (d : D) (k v : V) (r : D) : Prop := (∀ a p b, d = a ++ p :: b → (∀ q ∈ a, sameKey q.1 k = false) → sameKey p.1 k = true → r = a ++ (p.1, v) :: b) ∧ ((∀ q ∈ d, sameKey q.1 k = false) → r = d ++ [(k, v)])
theorem putD_iff {k v} : ∀ {d r}, PutD d k v r ↔ r = putD d k v
  | [], r => ⟨fun h => h.2 (fun _ q => by cases q), fun h => ⟨fun a p b q => by simp at q, fun _ => h⟩⟩
  | p :: d, r => by
    unfold putD
    cases h : sameKey p.1 k with
    | true =>
      rw [if_pos rfl]
      constructor
      · intro l; exact l.1 [] p d rfl (fun _ q => by cases q) h
      · intro l; refine ⟨fun a q b e na hq => ?_, fun n => ?_⟩
        · cases a with
          | nil => cases e; exact l
          | cons x a => cases e; rw [na _ (List.mem_cons_self ..)] at h; cases h
        · rw [n _ (List.mem_cons_self ..)] at h; cases h
    | false =>
      rw [if_neg (by decide)]
      have ih := (putD_iff (k := k) (v := v) (d := d) (r := putD d k v)).2 rfl
      constructor
      · intro l
        by_cases n : ∀ q ∈ d, sameKey q.1 k = false
        · rw [l.2 fun q hq => (List.mem_cons.1 hq).elim (fun e => e ▸ h) (n q), ih.2 n]; rfl
        · have : ∃ a q b, d = a ++ q :: b ∧ (∀ x ∈ a, sameKey x.1 k = false) ∧ sameKey q.1 k = true := by
            clear l ih; induction d with
            | nil => exact absurd (fun _ q => by cases q) n
            | cons x d ih =>
              cases hx : sameKey x.1 k with
              | true => exact ⟨[], x, d, rfl, fun _ q => (by cases q), hx⟩
              | false =>
                obtain ⟨a, q, b, rfl, h1, h2⟩ := ih fun z => n fun q hq => (List.mem_cons.1 hq).elim (fun e => e ▸ hx) (z q)
                exact ⟨x :: a, q, b, rfl, fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ hx) (h1 y), h2⟩
          obtain ⟨a, q, b, e, h1, h2⟩ := this
          rw [l.1 (p :: a) q b (by rw [e]; rfl) (fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ h) (h1 y)) h2, ih.1 a q b e h1 h2]; rfl
      · rintro rfl; refine ⟨fun a q b e na hq => ?_, fun n => ?_⟩
        · cases a with
          | nil => cases e; rw [hq] at h; cases h
          | cons x a => cases e; rw [ih.1 a q b rfl (fun y hy => na y (List.mem_cons_of_mem _ hy)) hq]; rfl
        · rw [ih.2 fun q hq => n q (List.mem_cons_of_mem _ hq)]; rfl

/-! ### docmodule -/
/-- `a and b` of two conditions, or `a or b`, by calls -/
def isA (n : String) (a : List V) : M Bool := do return (← call n a).truth
def IsA (n : String) (a : List V) (w : World) (s : S) (y : R V) (Yes No : S → Prop) : Prop := On (w.ask n a s) y fun v s => (v.truth = true → Yes s) ∧ (¬v.truth = true → No s)
theorem isA_iff {n a w s y} {A B : S → Prop} {k : Bool → S → R V} (h1 : ∀ s, A s ↔ y = k true s) (h2 : ∀ s, B s ↔ y = k false s) : IsA n a w s y A B ↔ y = Then (isA n a w s) k := by
  unfold isA; simp only [bind_run, ask_run, then_then, pure_run, then_ok]
  refine on_iff fun v _ => ?_
  cases v.truth with
  | true => exact ⟨fun l => (h1 _).1 (l.1 rfl), fun l => ⟨fun _ => (h1 _).2 l, fun q => absurd rfl q⟩⟩
  | false => exact ⟨fun l => (h2 _).1 (l.2 (by decide)), fun l => ⟨fun q => (by cases q), fun _ => (h2 _).2 l⟩⟩
def crumbs (done : List T) : List T → List T
  | [] => []
  | [p] => [p]
  | p :: l => (cs "<a href=\"" ++ (joinC 46 (done ++ [p]) ++ (cs ".html\" class=\"white\">" ++ (p ++ cs "</a>")))) :: crumbs (done ++ [p]) l
/-- Each part of the name but the last one is a link to the package that ends with it. -/
def Crumbs (ps ls : List T) : Prop := ls.length = ps.length ∧ ∀ i p, ps[i]? = some p → (i + 1 = ps.length → ls[i]? = some p) ∧ (i + 1 < ps.length → ls[i]? = some (cs "<a href=\"" ++ (joinC 46 (ps.take (i + 1)) ++ (cs ".html\" class=\"white\">" ++ (p ++ cs "</a>")))))
theorem crumbs_law : ∀ (l d : List T), (crumbs d l).length = l.length ∧ ∀ i p, l[i]? = some p → (i + 1 = l.length → (crumbs d l)[i]? = some p) ∧ (i + 1 < l.length → (crumbs d l)[i]? = some (cs "<a href=\"" ++ (joinC 46 (d ++ l.take (i + 1)) ++ (cs ".html\" class=\"white\">" ++ (p ++ cs "</a>")))))
  | [], d => ⟨rfl, fun i p h => by simp at h⟩
  | [q], d => ⟨rfl, fun i p h => by cases i with
    | zero => cases h; exact ⟨fun _ => rfl, fun h => by simp at h⟩
    | succ i => simp at h⟩
  | q :: r :: l, d => by
    obtain ⟨h1, h2⟩ := crumbs_law (r :: l) (d ++ [q])
    refine ⟨congrArg Nat.succ h1, fun i p h => ?_⟩
    cases i with
    | zero => cases h; exact ⟨fun h => by simp at h, fun _ => rfl⟩
    | succ i =>
      obtain ⟨a, b⟩ := h2 i p h
      refine ⟨fun e => a (Nat.succ.inj e), fun e => ?_⟩
      have := b (Nat.lt_of_succ_lt_succ e)
      show (crumbs (d ++ [q]) (r :: l))[i]? = _
      rw [this]; simp only [List.append_assoc, List.singleton_append, List.take_succ_cons]
theorem crumbs_iff {ps ls} : Crumbs ps ls ↔ ls = crumbs [] ps := by
  have law := crumbs_law ps []
  constructor
  · rintro ⟨h1, h2⟩
    refine List.ext_getElem? fun i => ?_
    by_cases h : i < ps.length
    · have e := List.getElem?_eq_getElem h
      by_cases q : i + 1 = ps.length
      · rw [(h2 i _ e).1 q, (law.2 i _ e).1 q]
      · have q : i + 1 < ps.length := by omega
        rw [(h2 i _ e).2 q, (law.2 i _ e).2 q]; rfl
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [law.1]; omega)]
  · rintro rfl; exact law
def fileOf (o : V) : M T := do
  let v ← tryX (do
    let p ← call "inspect.getabsfile" [o]
    let u ← call "urllib.request.pathname2url" [p]
    call "self.filelink" [u, p]) ["TypeError"] fun _ => return st "(built-in)"
  text v
def FileOf (o : V) (w : World) (s : S) (y : R V) (K : T → S → Prop) : Prop := Step (fun z => Tried (fun x : R V => On (w.ask "inspect.getabsfile" [o] s) x fun p s => On (w.ask "urllib.request.pathname2url" [p] s) x fun u s => x = w.ask "self.filelink" [u, p] s) ["TypeError"] z
  (fun _ s => z = (.ok (.str (cs "(built-in)")), s)) fun v s => z = (.ok v, s)) y fun v s => IsText v s y fun t => K t s
theorem fileOf_iff {o w s y} {K : T → S → Prop} {k : T → S → R V} (h : ∀ t s, K t s ↔ y = k t s) : FileOf o w s y K ↔ y = Then (fileOf o w s) k := by
  unfold fileOf; simp only [bind_run, ask_run, try_else, then_then]
  exact step_iff (fun _ => tried_iff (fun _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl) fun _ _ => isText_iff fun _ => h _ _
def noItem (v : V) : X := typeX (cs "'" ++ (typeName v ++ cs "' object is not subscriptable"))
/-- `$Revision: 1.2 $` is cut to the number; another text, a tuple or a list stays. -/
def revision (v : V) : M V := match v with
  | .str t => return .str (if cs "$Revision: " <+: t ∧ t.getLast? = some 36 then Bd.strip (t.drop 11).dropLast else t)
  | v => if plain v = true then raise (noItem v) else if v.members.isSome = true then return v else raise badShape
def versionOf (o : V) : M (List T) := do
  let v ← call "self._get_version" [o]
  if v.truth = true then
    let v ← revision v
    let e ← pctM strM (← call "self.escape" [v])
    return [cs "version " ++ e]
  else return []
def dateOf (o : V) : M (List T) := do
  if (← isA "hasattr" [o, st "__date__"]) = true then
    let d ← strM (← readP o "__date__")
    let e ← told "self.escape" [.str d]
    return [e]
  else return []
def Revision (v : V) (s : S) (y : R V) (K : V → Prop) : Prop :=
  (∀ t, v = .str t → (∀ u r, t = cs "$Revision: " ++ (u ++ cs "$") → Inner u r → K (.str r)) ∧ ((¬∃ u, t = cs "$Revision: " ++ (u ++ cs "$")) → K (.str t))) ∧
  ((∀ t, v ≠ .str t) → (plain v = true → y = (.error (typeX (cs "'" ++ (typeName v ++ cs "' object is not subscriptable"))), s)) ∧ (¬plain v = true → (v.members.isSome = true → K v) ∧ (¬v.members.isSome = true → y = (.error badShape, s))))
theorem revision_iff {v w s y} {K : V → Prop} {k : V → S → R V} (h : ∀ v, K v ↔ y = k v s) : Revision v s y K ↔ y = Then (revision v w s) k := by
  by_cases q : ∃ t, v = .str t
  · obtain ⟨t, rfl⟩ := q
    show _ ↔ y = k _ s
    rw [← h]
    by_cases r : ∃ u, t = cs "$Revision: " ++ (u ++ cs "$")
    · obtain ⟨u, rfl⟩ := r
      have e1 : cs "$Revision: " <+: cs "$Revision: " ++ (u ++ cs "$") ∧ (cs "$Revision: " ++ (u ++ cs "$")).getLast? = some 36 := ⟨⟨_, rfl⟩, by rw [← List.append_assoc]; exact List.getLast?_concat⟩
      have e2 : ((cs "$Revision: " ++ (u ++ cs "$")).drop 11).dropLast = u := by
        rw [show (cs "$Revision: " ++ (u ++ cs "$")).drop 11 = u ++ cs "$" from List.drop_left (l₁ := cs "$Revision: ")]; exact List.dropLast_concat
      rw [if_pos e1, e2]
      constructor
      · intro l; exact (l.1 _ rfl).1 u _ rfl (inner_iff.2 rfl)
      · intro l
        refine ⟨fun t e => ?_, fun n => absurd rfl (n _)⟩
        cases e
        refine ⟨fun u2 r2 e3 i => ?_, fun n => absurd ⟨u, rfl⟩ n⟩
        have : u = u2 := List.append_cancel_right (List.append_cancel_left e3)
        subst this; rw [inner_iff.1 i]; exact l
    · have e1 : ¬(cs "$Revision: " <+: t ∧ t.getLast? = some 36) := by
        rintro ⟨⟨x, rfl⟩, l⟩
        rcases List.eq_nil_or_concat x with rfl | ⟨u, c, rfl⟩
        · exact absurd l (by decide)
        · rw [List.concat_eq_append, ← List.append_assoc, List.getLast?_concat] at l; cases l; exact r ⟨u, by simp [cs]⟩
      rw [if_neg e1]
      exact ⟨fun l => (l.1 t rfl).2 r, fun l => ⟨fun t2 e => by cases e; exact ⟨fun u _ e => absurd ⟨u, e⟩ r, fun _ => l⟩, fun n => absurd rfl (n _)⟩⟩
  · have ne : ∀ t, v ≠ .str t := fun t e => q ⟨t, e⟩
    have e : revision v = if plain v = true then raise (noItem v) else if v.members.isSome = true then return v else raise badShape := by cases v <;> first | exact absurd rfl (ne _) | rfl
    rw [e, ite_run, ite_run, then_ite, then_ite]
    have z := if_iff (c := plain v = true) (y := y) (Iff.rfl (a := y = (.error (noItem v), s))) (if_iff (c := v.members.isSome = true) (h v) (Iff.rfl (a := y = (.error badShape, s))))
    exact ⟨fun l => z.1 (l.2 ne), fun l => ⟨fun t p => absurd p (ne t), fun _ => z.2 l⟩⟩
def VersionOf (o : V) (w : World) (s : S) (y : R V) (K : List T → S → Prop) : Prop := On (w.ask "self._get_version" [o] s) y fun v s =>
  (v.truth = true → Revision v s y fun v => On (w.ask "self.escape" [v] s) y fun e s => PctAt (fun v K => Str v w s y K) e s y fun e s => K [cs "version " ++ e] s) ∧ (¬v.truth = true → K [] s)
theorem versionOf_iff {o w s y} {K : List T → S → Prop} {k : List T → S → R V} (h : ∀ t s, K t s ↔ y = k t s) : VersionOf o w s y K ↔ y = Then (versionOf o w s) k := by
  unfold versionOf; simp only [bind_run, ask_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact on_iff fun _ _ => if_iff (revision_iff fun _ => on_iff fun _ s => pctM_iff (f := strM) (F := fun v K => Str v w s y K) (fun _ _ _ h => str_iff h) fun _ _ => h _ _) (h _ _)
def DateOf (o : V) (w : World) (s : S) (y : R V) (K : List T → S → Prop) : Prop := IsA "hasattr" [o, .str (cs "__date__")] w s y (fun s => ReadP o "__date__" w s y fun d s => Str d w s y fun d s => Told "self.escape" [.str d] w s y fun e s => K [e] s) fun s => K [] s
theorem dateOf_iff {o w s y} {K : List T → S → Prop} {k : List T → S → R V} (h : ∀ t s, K t s ↔ y = k t s) : DateOf o w s y K ↔ y = Then (dateOf o w s) k := by
  unfold dateOf; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact isA_iff (fun _ => by rw [if_pos rfl]; exact readP_iff fun _ _ => str_iff fun _ _ => told_iff_ fun _ _ => h _ _) fun _ => by rw [if_neg (by decide)]; exact h _ _
def locOf (o : V) : M T := do
  let d ← call "self.getdocloc" [o]
  if d = .none then return [] else
    let t ← strM d
    return cs "<br><a href=\"" ++ (t ++ cs "\">Module Reference</a>")
/-- :811-832 -/
def moduleHead (o : V) (name : T) : M T := do
  let file ← fileOf o
  let a ← versionOf o
  let b ← dateOf o
  let loc ← locOf o
  told "self.heading" [.str (cs "<strong class=\"title\">" ++ (joinC 46 (crumbs [] (splitC 46 name)) ++ (cs "</strong>" ++ (if a ++ b = [] then [] else cs " (" ++ (joinS (cs ", ") (a ++ b) ++ cs ")"))))),
    .str (cs "<a href=\".\">index</a><br>" ++ (file ++ loc))]
def LocOf (o : V) (w : World) (s : S) (y : R V) (K : T → S → Prop) : Prop := On (w.ask "self.getdocloc" [o] s) y fun d s => (d = .none → K [] s) ∧ (¬d = .none → Str d w s y fun t s => K (cs "<br><a href=\"" ++ (t ++ cs "\">Module Reference</a>")) s)
theorem locOf_iff {o w s y} {K : T → S → Prop} {k : T → S → R V} (h : ∀ t s, K t s ↔ y = k t s) : LocOf o w s y K ↔ y = Then (locOf o w s) k := by
  unfold locOf; simp only [bind_run, ask_run, ite_run, then_then, then_ite, pure_run, then_ok]; exact on_iff fun _ _ => if_iff (h _ _) (str_iff fun _ _ => h _ _)
/-- The name with links to the packages, the version and the date in brackets when there are any, and on the other side the index, the file and the place of the reference -/
def ModuleHead (o : V) (name : T) (w : World) (s : S) (y : R V) (K : T → S → Prop) : Prop := FileOf o w s y fun file s => VersionOf o w s y fun a s => DateOf o w s y fun b s => LocOf o w s y fun loc s =>
  ∀ ps, Parts 46 name ps → ∀ ls, Crumbs ps ls → ∀ info, (a ++ b = [] → info = []) ∧ (¬a ++ b = [] → info = cs " (" ++ (joinS (cs ", ") (a ++ b) ++ cs ")")) →
    Told "self.heading" [.str (cs "<strong class=\"title\">" ++ (joinC 46 ls ++ (cs "</strong>" ++ info))), .str (cs "<a href=\".\">index</a><br>" ++ (file ++ loc))] w s y K
theorem moduleHead_iff {o n w s y} {K : T → S → Prop} {k : T → S → R V} (h : ∀ t s, K t s ↔ y = k t s) : ModuleHead o n w s y K ↔ y = Then (moduleHead o n w s) k := by
  have e : ∀ {c : Prop} [Decidable c] {a b r : T}, ((c → r = a) ∧ (¬c → r = b)) ↔ r = if c then a else b := fun {c} _ {a b r} => by by_cases h : c <;> simp [h]
  unfold moduleHead ModuleHead; simp only [bind_run, then_then, the_iff fun _ => parts_iff, the_iff fun _ => crumbs_iff, the_iff fun _ => e]
  exact fileOf_iff fun _ _ => versionOf_iff fun _ _ => dateOf_iff fun _ _ => locOf_iff fun _ _ => told_iff_ h
/-- `(inspect.getmodule(value) or object) is object` -/
def atHome (v o : V) : M Bool := do let m ← call "inspect.getmodule" [v]; return decide (m.truth = true → m = o)
def AtHome (v o : V) (w : World) (s : S) (y : R V) (Yes No : S → Prop) : Prop := On (w.ask "inspect.getmodule" [v] s) y fun m s => ((m.truth = true → m = o) → Yes s) ∧ (¬(m.truth = true → m = o) → No s)
theorem atHome_iff {v o w s y} {A B : S → Prop} {k : Bool → S → R V} (h1 : ∀ s, A s ↔ y = k true s) (h2 : ∀ s, B s ↔ y = k false s) : AtHome v o w s y A B ↔ y = Then (atHome v o w s) k := by
  unfold atHome; simp only [bind_run, ask_run, then_then, pure_run, then_ok]
  refine on_iff fun m _ => ?_
  by_cases q : m.truth = true → m = o
  · rw [decide_eq_true q]; exact ⟨fun l => (h1 _).1 (l.1 q), fun l => ⟨fun _ => (h1 _).2 l, fun n => absurd q n⟩⟩
  · rw [decide_eq_false q]; exact ⟨fun l => (h2 _).1 (l.2 q), fun l => ⟨fun n => absurd n q, fun _ => (h2 _).2 l⟩⟩
def keyed (p : V) : M (T × V) := do let (k, v) ← pair p; return (← text k, v)
def Keyed (p : V) (s : S) (y : R V) (K : T → V → Prop) : Prop := IsPair p s y fun k v => IsText k s y fun k => K k v
theorem keyed_iff {p w s y} {K : T → V → Prop} {k : T × V → S → R V} (h : ∀ a b, K a b ↔ y = k (a, b) s) : Keyed p s y K ↔ y = Then (keyed p w s) k := by
  unfold keyed; simp only [bind_run, then_then, pure_run, then_ok]; exact isPair_iff fun _ _ => isText_iff fun _ => h _ _
def vis (k : T) (all o : V) : M Bool := isA "visiblename" [.str k, all, o]
/-- :838-845 -/
def classStep (all o p : V) (a : List V × D) : M (List V × D) := do
  let (k, v) ← keyed p
  if (← (if all ≠ .none then return true else atHome v o : M Bool)) = true then
    if (← vis k all o) = true then return (a.1 ++ [V.list [.str k, v]], putD (putD a.2 (.str k) (.str (35 :: k))) v (.str (35 :: k))) else return a
  else return a
def ClassStep (all o : V) (w : World) (y : R V) (p : V) (a : List V × D) (s : S) (K : List V × D → S → Prop) : Prop := Keyed p s y fun k v =>
  let Shown (s : S) : Prop := IsA "visiblename" [.str k, all, o] w s y (fun s => ∀ d, PutD a.2 (.str k) (.str (cs "#" ++ k)) d → ∀ e, PutD d v (.str (cs "#" ++ k)) e → K (a.1 ++ [V.list [.str k, v]], e) s) fun s => K a s
  (all ≠ .none → Shown s) ∧ (¬all ≠ .none → AtHome v o w s y Shown fun s => K a s)
theorem classStep_iff {all o w y p a s} {K : List V × D → S → Prop} {k : List V × D → S → R V} (h : ∀ a s, K a s ↔ y = k a s) : ClassStep all o w y p a s K ↔ y = Then (classStep all o p a w s) k := by
  unfold classStep ClassStep vis; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok, the_iff fun _ => putD_iff, if_true, reduceCtorEq, if_false]
  have q : ∀ {n v} s, IsA "visiblename" [.str n, all, o] w s y (fun s => K (a.1 ++ [V.list [.str n, v]], putD (putD a.2 (.str n) (.str (cs "#" ++ n))) v (.str (cs "#" ++ n))) s) (fun s => K a s) ↔
    y = Then (isA "visiblename" [.str n, all, o] w s) fun b s => if b = true then k (a.1 ++ [V.list [.str n, v]], putD (putD a.2 (.str n) (.str (35 :: n))) v (.str (35 :: n))) s else k a s := fun s =>
      isA_iff (fun _ => by rw [if_pos rfl]; exact h _ _) fun _ => by rw [if_neg (by decide)]; exact h _ _
  exact keyed_iff fun _ _ => if_iff (q _) (atHome_iff (fun _ => by rw [if_pos rfl]; exact q _) fun _ => by rw [if_neg (by decide)]; exact h _ _)
/-- :848-854 -/
def baseStep (name : T) (b : V) (d : D) : M D := do
  let k ← readP b "__name__"
  let mn ← readP b "__module__"
  let m ← call "sys.modules.get" [mn]
  if (← neM mn (.str name)).truth = true then
    if m.truth = true then
      if (← isA "hasattr" [m, k]) = true then
        let x ← call "getattr" [m, k]
        if x = b ∧ hasKey d k = false then
          let mn ← text mn
          let t ← text k
          return putD (putD d k (.str (mn ++ (cs ".html#" ++ t)))) b (.str (mn ++ (cs ".html#" ++ t)))
        else return d
      else return d
    else return d
  else return d
/-- A base that stands under its name in another module gets a link to the page of this module, unless its name has one already. -/
def BaseStep (name : T) (w : World) (y : R V) (b : V) (d : D) (s : S) (K : D → S → Prop) : Prop := ReadP b "__name__" w s y fun k s => ReadP b "__module__" w s y fun mn s => On (w.ask "sys.modules.get" [mn] s) y fun m s => Differs mn (.str name) w s y fun e s =>
  (e.truth = true → (m.truth = true → IsA "hasattr" [m, k] w s y (fun s => On (w.ask "getattr" [m, k] s) y fun x s =>
    (x = b ∧ hasKey d k = false → IsText mn s y fun mn => IsText k s y fun t => ∀ e, PutD d k (.str (mn ++ (cs ".html#" ++ t))) e → ∀ f, PutD e b (.str (mn ++ (cs ".html#" ++ t))) f → K f s) ∧ (¬(x = b ∧ hasKey d k = false) → K d s)) fun s => K d s) ∧
    (¬m.truth = true → K d s)) ∧ (¬e.truth = true → K d s)
theorem baseStep_iff {n w y b d s} {K : D → S → Prop} {k : D → S → R V} (h : ∀ a s, K a s ↔ y = k a s) : BaseStep n w y b d s K ↔ y = Then (baseStep n b d w s) k := by
  unfold baseStep BaseStep; simp only [bind_run, ask_run, ite_run, then_then, then_ite, pure_run, then_ok, the_iff fun _ => putD_iff]
  exact readP_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => differs_iff fun _ _ => if_iff (if_iff (isA_iff (fun _ => by rw [if_pos rfl]; exact on_iff fun _ _ => if_iff (isText_iff fun _ => isText_iff fun _ => h _ _) (h _ _)) fun _ => by rw [if_neg (by decide)]; exact h _ _) (h _ _)) (h _ _)
def basesStep (name : T) (p : V) (d : D) : M D := do
  let (_, v) ← keyed p
  let l ← listM (← readP v "__bases__")
  fold (baseStep name) l d
def BasesStep (name : T) (w : World) (y : R V) (p : V) (d : D) (s : S) (K : D → S → Prop) : Prop := Keyed p s y fun _ v => ReadP v "__bases__" w s y fun l s => IsList l s y fun l => Fold (BaseStep name w y) K l d s
theorem basesStep_iff {n w y p d s} {K : D → S → Prop} {k : D → S → R V} (h : ∀ a s, K a s ↔ y = k a s) : BasesStep n w y p d s K ↔ y = Then (basesStep n p d w s) k := by
  unfold basesStep; simp only [bind_run, then_then]
  exact keyed_iff fun _ _ => readP_iff fun _ _ => isList_iff fun _ => fold_iff (P := BaseStep n w y) (f := baseStep n) (fun _ _ _ _ _ h => baseStep_iff h) h _ _ _
/-- :856-865 -/
def funcStep (all o p : V) (a : List V × D) : M (List V × D) := do
  let (k, v) ← keyed p
  if (← (if all ≠ .none then return true else do if (← isA "inspect.isbuiltin" [v]) = true then return true else atHome v o : M Bool)) = true then
    if (← vis k all o) = true then
      if (← isA "inspect.isfunction" [v]) = true then return (a.1 ++ [V.list [.str k, v]], putD (putD a.2 (.str k) (.str (35 :: 45 :: k))) v (.str (35 :: 45 :: k)))
      else return (a.1 ++ [V.list [.str k, v]], putD a.2 (.str k) (.str (35 :: 45 :: k)))
    else return a
  else return a
def FuncStep (all o : V) (w : World) (y : R V) (p : V) (a : List V × D) (s : S) (K : List V × D → S → Prop) : Prop := Keyed p s y fun k v =>
  let Shown (s : S) : Prop := IsA "visiblename" [.str k, all, o] w s y (fun s => ∀ d, PutD a.2 (.str k) (.str (cs "#-" ++ k)) d → IsA "inspect.isfunction" [v] w s y (fun s => ∀ e, PutD d v (.str (cs "#-" ++ k)) e → K (a.1 ++ [V.list [.str k, v]], e) s) fun s => K (a.1 ++ [V.list [.str k, v]], d) s) fun s => K a s
  (all ≠ .none → Shown s) ∧ (¬all ≠ .none → IsA "inspect.isbuiltin" [v] w s y Shown fun s => AtHome v o w s y Shown fun s => K a s)
theorem funcStep_iff {all o w y p a s} {K : List V × D → S → Prop} {k : List V × D → S → R V} (h : ∀ a s, K a s ↔ y = k a s) : FuncStep all o w y p a s K ↔ y = Then (funcStep all o p a w s) k := by
  unfold funcStep FuncStep vis; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok, the_iff fun _ => putD_iff, if_true]
  have q : ∀ {n v} s, IsA "visiblename" [.str n, all, o] w s y (fun s => IsA "inspect.isfunction" [v] w s y (fun s => K (a.1 ++ [V.list [.str n, v]], putD (putD a.2 (.str n) (.str (cs "#-" ++ n))) v (.str (cs "#-" ++ n))) s) fun s => K (a.1 ++ [V.list [.str n, v]], putD a.2 (.str n) (.str (cs "#-" ++ n))) s) (fun s => K a s) ↔
    y = Then (isA "visiblename" [.str n, all, o] w s) fun b s => if b = true then Then (isA "inspect.isfunction" [v] w s) fun b s => if b = true then k (a.1 ++ [V.list [.str n, v]], putD (putD a.2 (.str n) (.str (35 :: 45 :: n))) v (.str (35 :: 45 :: n))) s else k (a.1 ++ [V.list [.str n, v]], putD a.2 (.str n) (.str (35 :: 45 :: n))) s else k a s := fun s =>
      isA_iff (fun _ => by rw [if_pos rfl]; exact isA_iff (fun _ => by rw [if_pos rfl]; exact h _ _) fun _ => by rw [if_neg (by decide)]; exact h _ _) fun _ => by rw [if_neg (by decide)]; exact h _ _
  refine keyed_iff fun _ _ => if_iff (q _) (isA_iff (fun _ => ?_) fun _ => ?_)
  · simp only [if_true]; exact q _
  · simp only [reduceCtorEq, if_false]; exact atHome_iff (fun _ => by rw [if_pos rfl]; exact q _) fun _ => by rw [if_neg (by decide)]; exact h _ _
def dataStep (all o p : V) (a : List V) : M (List V) := do
  let (k, v) ← keyed p
  if (← vis k all o) = true then return a ++ [V.list [.str k, v]] else return a
def DataStep (all o : V) (w : World) (y : R V) (p : V) (a : List V) (s : S) (K : List V → S → Prop) : Prop := Keyed p s y fun k v => IsA "visiblename" [.str k, all, o] w s y (fun s => K (a ++ [V.list [.str k, v]]) s) fun s => K a s
theorem dataStep_iff {all o w y p a s} {K : List V → S → Prop} {k : List V → S → R V} (h : ∀ a s, K a s ↔ y = k a s) : DataStep all o w y p a s K ↔ y = Then (dataStep all o p a w s) k := by
  unfold dataStep vis; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact keyed_iff fun _ _ => isA_iff (fun _ => by rw [if_pos rfl]; exact h _ _) fun _ => by rw [if_neg (by decide)]; exact h _ _
end PyLean.TextLibs.Pdb.Out.Dt.Pd
