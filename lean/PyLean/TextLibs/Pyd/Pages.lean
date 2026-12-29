import PyLean.TextLibs.Pyd.Module

/-! Lib/pydoc.py: the end of HTMLDoc.docmodule (:791-908) and HTMLDoc.index (:1176-1189), with their laws. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- A module of a package: its name, whether it is a package, whether another one hides it -/
abbrev Pkg := T × Bool × Bool
/-- The order of the tuples; what they have in common is left out. -/
def lessP (a b : Pkg) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ ((a.2.1 = false ∧ b.2.1 = true) ∨ (a.2.1 = b.2.1 ∧ a.2.2 = false ∧ b.2.2 = true)))
instance (a b : Pkg) : Decidable (lessP a b) := inferInstanceAs (Decidable (_ ∨ _))
def insertP (x : Pkg) : List Pkg → List Pkg
  | [] => [x]
  | y :: l => if lessP y x then y :: insertP x l else x :: y :: l
def sortP : List Pkg → List Pkg
  | [] => []
  | x :: l => insertP x (sortP l)
def SortedP (l r : List Pkg) : Prop := r.Perm l ∧ r.Pairwise fun a b => ¬lessP b a
theorem lessP_total {a b : Pkg} (h1 : ¬lessP a b) (h2 : ¬lessP b a) : a = b := by
  obtain ⟨a, p, q⟩ := a; obtain ⟨b, p', q'⟩ := b
  unfold lessP at h1 h2; simp only at h1 h2
  have e : a = b := by
    exact List.le_antisymm (List.not_lt.1 fun h => h2 (.inl h)) (List.not_lt.1 fun h => h1 (.inl h))
  subst e
  cases p <;> cases p' <;> cases q <;> cases q' <;> simp_all
theorem lessP_trans {a b c : Pkg} (h1 : lessP a b) (h2 : lessP b c) : lessP a c := by
  obtain ⟨a, p, q⟩ := a; obtain ⟨b, p', q'⟩ := b; obtain ⟨c, p2, q2⟩ := c
  unfold lessP at *; simp only at *
  rcases h1 with h1 | ⟨rfl, h1⟩
  · rcases h2 with h2 | ⟨rfl, _⟩
    · exact .inl (List.lt_trans h1 h2)
    · exact .inl h1
  · rcases h2 with h2 | ⟨rfl, h2⟩
    · exact .inl h2
    · refine .inr ⟨rfl, ?_⟩
      cases p <;> cases p' <;> cases p2 <;> cases q <;> cases q' <;> cases q2 <;> simp_all
theorem insertP_perm (x) : ∀ l, (insertP x l).Perm (x :: l)
  | [] => .refl _
  | y :: l => by unfold insertP; split
                 · exact ((insertP_perm x l).cons y).trans (.swap ..)
                 · exact .refl _
theorem insertP_sorted (x) : ∀ l : List Pkg, l.Pairwise (fun a b => ¬lessP b a) → (insertP x l).Pairwise fun a b => ¬lessP b a
  | [], _ => List.pairwise_singleton _ _
  | y :: l, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    unfold insertP; split
    · rename_i q
      refine List.pairwise_cons.2 ⟨fun z hz => ?_, insertP_sorted x l h2⟩
      rcases List.mem_cons.1 ((insertP_perm x l).mem_iff.1 hz) with rfl | hz
      · intro r
        have irr : ∀ a : Pkg, ¬lessP a a := fun a h => by
          unfold lessP at h; rcases h with h | ⟨_, h⟩
          · exact List.lt_irrefl _ h
          · rcases h with ⟨h, h'⟩ | ⟨_, h, h'⟩ <;> rw [h] at h' <;> cases h'
        exact irr _ (lessP_trans q r)
      · exact h1 z hz
    · rename_i q
      refine List.pairwise_cons.2 ⟨fun z hz => ?_, h⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact q
      · intro r
        by_cases e : lessP z y
        · exact h1 z hz e
        · by_cases e2 : lessP y z
          · exact q (lessP_trans e2 r)
          · have := lessP_total e e2; subst this; exact q r
theorem sortP_law : ∀ l, SortedP l (sortP l)
  | [] => ⟨.refl _, List.Pairwise.nil⟩
  | x :: l => ⟨(insertP_perm x _).trans ((sortP_law l).1.cons x), insertP_sorted x _ (sortP_law l).2⟩
theorem sortedP_unique : ∀ a b : List Pkg, a.Perm b → a.Pairwise (fun a b => ¬lessP b a) → b.Pairwise (fun a b => ¬lessP b a) → a = b
  | [], b, p, _, _ => p.nil_eq
  | x :: a, [], p, _, _ => absurd p.length_eq (by simp)
  | x :: a, y :: b, p, h1, h2 => by
    obtain ⟨p1, q1⟩ := List.pairwise_cons.1 h1; obtain ⟨p2, q2⟩ := List.pairwise_cons.1 h2
    have e : x = y := by
      rcases List.mem_cons.1 (p.mem_iff.1 (List.mem_cons_self ..)) with e | hx
      · exact e
      · rcases List.mem_cons.1 (p.mem_iff.2 (List.mem_cons_self ..)) with e | hy
        · exact e.symm
        · exact lessP_total (p2 x hx) (p1 y hy)
    subst e; rw [sortedP_unique a b (p.cons_inv) q1 q2]
theorem sortedP_iff {l r} : SortedP l r ↔ r = sortP l := ⟨fun h => sortedP_unique _ _ (h.1.trans (sortP_law l).1.symm) h.2 (sortP_law l).2, fun h => h ▸ sortP_law l⟩

/-- `importer, modname, ispkg = x` -/
def pkgOf (v : V) : M (T × Bool) := match v.members with | some [_, .str n, .bool b] => return (n, b) | _ => raise badShape
def IsPkg (v : V) (s : S) (y : R V) (K : T → Bool → Prop) : Prop := (∀ i n b, v.members = some [i, .str n, .bool b] → K n b) ∧ ((¬∃ i n b, v.members = some [i, .str n, .bool b]) → y = (.error badShape, s))
theorem pkgOf_iff {v w s y} {K : T → Bool → Prop} {k : T × Bool → S → R V} (h : ∀ a b, K a b ↔ y = k (a, b) s) : IsPkg v s y K ↔ y = Then (pkgOf v w s) k := by
  by_cases q : ∃ i n b, v.members = some [i, .str n, .bool b]
  · obtain ⟨i, n, b, e⟩ := q
    have : pkgOf v = return (n, b) := by unfold pkgOf; rw [e]
    rw [this]
    exact ⟨fun l => (h _ _).1 (l.1 i n b e), fun l => ⟨fun _ _ _ e2 => by rw [e] at e2; cases e2; exact (h _ _).2 l, fun n2 => absurd ⟨i, n, b, e⟩ n2⟩⟩
  · have : pkgOf v = raise badShape := by
      unfold pkgOf; split
      · rename_i i n b e; exact absurd ⟨i, n, b, e⟩ q
      · rfl
    rw [this]; exact ⟨fun l => l.2 q, fun l => ⟨fun i n b e => absurd ⟨i, n, b, e⟩ q, fun _ => l⟩⟩
def pkgStep (p : V) (a : List Pkg) : M (List Pkg) := do let (n, b) ← pkgOf p; return a ++ [(n, b, false)]
def PkgStep (y : R V) (p : V) (a : List Pkg) (s : S) (K : List Pkg → S → Prop) : Prop := IsPkg p s y fun n b => K (a ++ [(n, b, false)]) s
theorem pkgStep_iff {w y p a s} {K : List Pkg → S → Prop} {k : List Pkg → S → R V} (h : ∀ a s, K a s ↔ y = k a s) : PkgStep y p a s K ↔ y = Then (pkgStep p a w s) k := by
  unfold pkgStep; simp only [bind_run, then_then, pure_run, then_ok]; exact pkgOf_iff fun _ _ => h _ _

/-- One of the documents of a section -/
def docStep (rest : List V) (p : V) (a : List T) : M (List T) := do let (k, v) ← keyed p; let t ← told "self.document" (v :: .str k :: rest); return a ++ [t]
def DocStep (rest : List V) (w : World) (y : R V) (p : V) (a : List T) (s : S) (K : List T → S → Prop) : Prop := Keyed p s y fun k v => Told "self.document" (v :: .str k :: rest) w s y fun t s => K (a ++ [t]) s
theorem docStep_iff {r w y p a s} {K : List T → S → Prop} {k : List T → S → R V} (h : ∀ a s, K a s ↔ y = k a s) : DocStep r w y p a s K ↔ y = Then (docStep r p a w s) k := by
  unfold docStep; simp only [bind_run, then_then, pure_run, then_ok]; exact keyed_iff fun _ _ => told_iff_ fun _ _ => h _ _
def bigsec (title cls : String) (contents : V) : M T := told "self.bigsection" [st title, st cls, contents]
def Bigsec (title cls : String) (contents : V) (w : World) (s : S) (y : R V) (K : T → S → Prop) : Prop := Told "self.bigsection" [.str (cs title), .str (cs cls), contents] w s y K
/-- :874-886 -/
def packagePart (o : V) (name : T) (modules : List V) : M T := do
  if (← isA "hasattr" [o, st "__path__"]) = true then
    let l ← listM (← call "pkgutil.iter_modules" [← readP o "__path__"])
    let ps ← fold pkgStep l []
    let c ← call "self.multicolumn" [V.list ((sortP ps).map fun p => V.list [.str p.1, .str name, .bool p.2.1, .int 0]), .meth (cs "self.modpkglink")]
    bigsec "Package Contents" "pkg-content" c
  else if modules ≠ [] then
    let c ← call "self.multicolumn" [V.list modules, .meth (cs "<lambda>")]
    bigsec "Modules" "pkg-content" c
  else return []
/-- `lambda t: self.modulelink(t[1])` -/
def moduleItem (t : V) : M V := do let (_, m) ← pair t; call "self.modulelink" [m]
def ModuleItem (t : V) (w : World) (s : S) (y : R V) : Prop := IsPair t s y fun _ m => y = w.ask "self.modulelink" [m] s
theorem moduleItem_iff {t w s y} : ModuleItem t w s y ↔ y = moduleItem t w s := by unfold moduleItem; rw [bind_run]; exact isPair_iff fun _ _ => Iff.rfl
/-- The modules of a package in the order of their names, or the modules that another module has, in columns -/
def PackagePart (o : V) (name : T) (modules : List V) (w : World) (s : S) (y : R V) (K : T → S → Prop) : Prop := IsA "hasattr" [o, .str (cs "__path__")] w s y
  (fun s => ReadP o "__path__" w s y fun p s => On (w.ask "pkgutil.iter_modules" [p] s) y fun l s => IsList l s y fun l => Fold (PkgStep y) (fun ps s => ∀ r, SortedP ps r →
    On (w.ask "self.multicolumn" [V.list (r.map fun p => V.list [.str p.1, .str name, .bool p.2.1, .int 0]), .meth (cs "self.modpkglink")] s) y fun c s => Bigsec "Package Contents" "pkg-content" c w s y K) l [] s)
  fun s => (modules ≠ [] → On (w.ask "self.multicolumn" [V.list modules, .meth (cs "<lambda>")] s) y fun c s => Bigsec "Modules" "pkg-content" c w s y K) ∧ (¬modules ≠ [] → K [] s)
theorem packagePart_iff {o n m w s y} {K : T → S → Prop} {k : T → S → R V} (h : ∀ t s, K t s ↔ y = k t s) : PackagePart o n m w s y K ↔ y = Then (packagePart o n m w s) k := by
  unfold packagePart PackagePart bigsec Bigsec; simp only [bind_run, ask_run, ite_run, then_then, then_ite, pure_run, then_ok, the_iff fun _ => sortedP_iff]
  refine isA_iff (fun _ => ?_) fun _ => ?_
  · rw [if_pos rfl]; exact readP_iff fun _ _ => on_iff fun _ _ => isList_iff fun _ => fold_iff (P := PkgStep y) (f := pkgStep) (fun _ _ _ _ _ h => pkgStep_iff h) (fun _ _ => on_iff fun _ _ => told_iff_ h) _ _ _
  · rw [if_neg (by decide)]; exact if_iff (on_iff fun _ _ => told_iff_ h) (h _ _)
/-- :888-906 -/
def classesPart (name : T) (classes : List V) (fd cd : D) : M T := do
  if classes = [] then return [] else
    let cl ← fold (fun p a => do let (_, v) ← keyed p; return a ++ [v]) classes []
    let t ← told "self.formattree" [← call "inspect.getclasstree" [V.list cl, .int 1], .str name]
    let ds ← fold (docStep [.str name, fd.val, cd.val]) classes [t]
    bigsec "Classes" "index" (.str (joinS (cs " ") ds))
def docsPart (title cls sep : String) (rest : List V) (l : List V) : M T := do
  if l = [] then return [] else
    let ds ← fold (docStep rest) l []
    bigsec title cls (.str (joinS (cs sep) ds))
def creditPart (attr : String) (title cls : String) (o : V) : M T := do
  if (← isA "hasattr" [o, st attr]) = true then
    let t ← strM (← readP o attr)
    let c ← call "self.markup" [.str t, .meth (cs "self.preformat")]
    bigsec title cls c
  else return []
def ClassesPart (name : T) (classes : List V) (fd cd : D) (w : World) (s : S) (y : R V) (K : T → S → Prop) : Prop := (classes = [] → K [] s) ∧ (¬classes = [] →
  Fold (fun p a s K => Keyed p s y fun _ v => K (a ++ [v]) s) (fun cl s => On (w.ask "inspect.getclasstree" [V.list cl, .int 1] s) y fun t s => Told "self.formattree" [t, .str name] w s y fun t s =>
    Fold (DocStep [.str name, fd.val, cd.val] w y) (fun ds s => Bigsec "Classes" "index" (.str (joinS (cs " ") ds)) w s y K) classes [t] s) classes [] s)
theorem classesPart_iff {n l f c w s y} {K : T → S → Prop} {k : T → S → R V} (h : ∀ t s, K t s ↔ y = k t s) : ClassesPart n l f c w s y K ↔ y = Then (classesPart n l f c w s) k := by
  unfold classesPart ClassesPart bigsec Bigsec; simp only [bind_run, ask_run, ite_run, then_then, then_ite, pure_run, then_ok]
  refine if_iff (h _ _) (fold_iff (P := fun p a s K => Keyed p s y fun _ v => K (a ++ [v]) s) (f := fun p a => do let (_, v) ← keyed p; return a ++ [v]) (fun _ _ _ _ _ h => ?_) (fun _ _ => on_iff fun _ _ => told_iff_ fun _ _ =>
    fold_iff (P := DocStep _ w y) (f := docStep _) (fun _ _ _ _ _ h => docStep_iff h) (fun _ _ => told_iff_ h) _ _ _) _ _ _)
  simp only [bind_run, then_then, pure_run, then_ok]; exact keyed_iff fun _ _ => h _ _
def DocsPart (title cls sep : String) (rest : List V) (l : List V) (w : World) (s : S) (y : R V) (K : T → S → Prop) : Prop := (l = [] → K [] s) ∧ (¬l = [] → Fold (DocStep rest w y) (fun ds s => Bigsec title cls (.str (joinS (cs sep) ds)) w s y K) l [] s)
theorem docsPart_iff {a b c r l w s y} {K : T → S → Prop} {k : T → S → R V} (h : ∀ t s, K t s ↔ y = k t s) : DocsPart a b c r l w s y K ↔ y = Then (docsPart a b c r l w s) k := by
  unfold docsPart DocsPart bigsec Bigsec; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact if_iff (h _ _) (fold_iff (P := DocStep _ w y) (f := docStep _) (fun _ _ _ _ _ h => docStep_iff h) (fun _ _ => told_iff_ h) _ _ _)
def CreditPart (attr title cls : String) (o : V) (w : World) (s : S) (y : R V) (K : T → S → Prop) : Prop := IsA "hasattr" [o, .str (cs attr)] w s y
  (fun s => ReadP o attr w s y fun a s => Str a w s y fun t s => On (w.ask "self.markup" [.str t, .meth (cs "self.preformat")] s) y fun c s => Bigsec title cls c w s y K) fun s => K [] s
theorem creditPart_iff {a b c o w s y} {K : T → S → Prop} {k : T → S → R V} (h : ∀ t s, K t s ↔ y = k t s) : CreditPart a b c o w s y K ↔ y = Then (creditPart a b c o w s) k := by
  unfold creditPart bigsec; simp only [bind_run, ask_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact isA_iff (fun _ => by rw [if_pos rfl]; exact readP_iff fun _ _ => str_iff fun _ _ => on_iff fun _ _ => told_iff_ h) fun _ => by rw [if_neg (by decide)]; exact h _ _
/-- :866-908 -/
def moduleBody (o : V) (name head : T) (modules classes funcs data : List V) (fd cd : D) : M V := do
  let d ← told "self.markup" [← call "getdoc" [o], .meth (cs "self.preformat"), fd.val, cd.val]
  let p ← packagePart o name modules
  let c ← classesPart name classes fd cd
  let f ← docsPart "Functions" "functions" " " [.str name, fd.val, cd.val] funcs
  let v ← docsPart "Data" "data" "<br>\n" [] data
  let a ← creditPart "__author__" "Author" "author" o
  let b ← creditPart "__credits__" "Credits" "credits" o
  return .str (head ++ (cs "<p>" ++ (around "<span class=\"code\">" d "</span>" ++ (cs "</p>\n" ++ (p ++ (c ++ (f ++ (v ++ (a ++ b)))))))))
def docModule (o : V) : M V := do
  let name ← readP o "__name__"
  let all ← tryX (readP o "__all__") ["AttributeError"] fun _ => return .none
  let name ← asText name "split"
  let head ← moduleHead o name
  let modules ← listM (← call "inspect.getmembers" [o, .meth (cs "inspect.ismodule")])
  let (classes, cd) ← fold (classStep all o) (← listM (← call "inspect.getmembers" [o, .meth (cs "inspect.isclass")])) ([], [])
  let cd ← fold (basesStep name) classes cd
  let (funcs, fd) ← fold (funcStep all o) (← listM (← call "inspect.getmembers" [o, .meth (cs "inspect.isroutine")])) ([], [])
  let data ← fold (dataStep all o) (← listM (← call "inspect.getmembers" [o, .meth (cs "isdata")])) []
  moduleBody o name head modules classes funcs data fd cd
/-- The name, the module and all further arguments are not looked at. -/
def docModuleA (o : V) (_name _mod : Option V) (_ignored : List V) : M V := docModule o
/-- The parts of the page, in this order; a part with nothing to show is left out. -/
def ModuleBody (o : V) (name head : T) (modules classes funcs data : List V) (fd cd : D) (w : World) (s : S) (y : R V) : Prop := On (w.ask "getdoc" [o] s) y fun d s => Told "self.markup" [d, .meth (cs "self.preformat"), fd.val, cd.val] w s y fun d s =>
  PackagePart o name modules w s y fun p s => ClassesPart name classes fd cd w s y fun c s => DocsPart "Functions" "functions" " " [.str name, fd.val, cd.val] funcs w s y fun f s => DocsPart "Data" "data" "<br>\n" [] data w s y fun v s =>
  CreditPart "__author__" "Author" "author" o w s y fun a s => CreditPart "__credits__" "Credits" "credits" o w s y fun b s => ∀ u, Around "<span class=\"code\">" d "</span>" u →
    y = (.ok (.str (head ++ (cs "<p>" ++ (u ++ (cs "</p>\n" ++ (p ++ (c ++ (f ++ (v ++ (a ++ b)))))))))), s)
theorem moduleBody_iff {o n h m c f d fd cd w s y} : ModuleBody o n h m c f d fd cd w s y ↔ y = moduleBody o n h m c f d fd cd w s := by
  unfold moduleBody ModuleBody; simp only [bind_run, ask_run, the_iff fun _ => around_iff]
  exact on_iff fun _ _ => told_iff_ fun _ _ => packagePart_iff fun _ _ => classesPart_iff fun _ _ => docsPart_iff fun _ _ => docsPart_iff fun _ _ => creditPart_iff fun _ _ => creditPart_iff fun _ _ => Iff.rfl
def Members (o : V) (pred : String) (w : World) (s : S) (y : R V) (K : List V → S → Prop) : Prop := On (w.ask "inspect.getmembers" [o, .meth (cs pred)] s) y fun l s => IsList l s y fun l => K l s
/-- `__all__` is None when it is missing. The members are gone through in the order of getmembers: the classes, their bases, the routines and the data. -/
def DocModuleAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "__name__" w s y fun name s =>
  Step (fun z => Has o "__all__" w s z (fun s => z = (.ok .none, s)) fun v s => z = (.ok v, s)) y fun all s => AsText name "split" s y fun name => ModuleHead o name w s y fun head s =>
  Members o "inspect.ismodule" w s y fun modules s => Members o "inspect.isclass" w s y fun l s => Fold (ClassStep all o w y) (fun (a : List V × D) s => Fold (BasesStep name w y) (fun cd s =>
    Members o "inspect.isroutine" w s y fun l s => Fold (FuncStep all o w y) (fun (b : List V × D) s => Members o "isdata" w s y fun l s => Fold (DataStep all o w y) (fun data s =>
      ModuleBody o name head modules a.1 b.1 data b.2 cd w s y) l [] s) l ([], []) s) a.1 a.2 s) l ([], []) s
theorem docModule_iff {o w s y} : DocModuleAt o w s y ↔ y = docModule o w s := by
  unfold docModule; simp only [bind_run, ask_run, try_else]
  exact readP_iff fun _ _ => step_iff (fun _ => has_iff (fun _ => Iff.rfl) fun _ _ => Iff.rfl) fun _ _ => asText_iff fun _ => moduleHead_iff fun _ _ => on_iff fun _ _ => isList_iff fun _ => on_iff fun _ _ => isList_iff fun _ =>
    fold_iff (P := ClassStep _ o w y) (f := classStep _ o) (fun _ _ _ _ _ h => classStep_iff h) (fun _ _ => fold_iff (P := BasesStep _ w y) (f := basesStep _) (fun _ _ _ _ _ h => basesStep_iff h) (fun _ _ => on_iff fun _ _ => isList_iff fun _ =>
      fold_iff (P := FuncStep _ o w y) (f := funcStep _ o) (fun _ _ _ _ _ h => funcStep_iff h) (fun _ _ => on_iff fun _ _ => isList_iff fun _ => fold_iff (P := DataStep _ o w y) (f := dataStep _ o) (fun _ _ _ _ _ h => dataStep_iff h) (fun _ _ => moduleBody_iff) _ _ _) _ _ _) _ _ _) _ _ _

/-! ### index -/
def surr (c : Nat) : Bool := decide (0xD800 ≤ c ∧ c ≤ 0xDFFF)
/-- `name in shadowed` and `shadowed[name] = 1`; sh is the dict that was given, d the one that is made without it. -/
def indexStep (sh : V) (p : V) (a : List Pkg × D) : M (List Pkg × D) := do
  let (n, b) ← pkgOf p
  if n.any surr = true then return a
  else if sh = .none then return (a.1 ++ [(n, b, hasKey a.2 (.str n))], putD a.2 (.str n) (.int 1))
  else
    let h ← call "in" [.str n, sh]
    let _ ← call "setitem" [sh, .str n, .int 1]
    return (a.1 ++ [(n, b, h.truth)], a.2)
def index (dir sh : V) : M V := do
  let l ← listM (← call "pkgutil.iter_modules" [V.list [dir]])
  let (ps, _) ← fold (indexStep sh) l ([], [])
  let c ← call "self.multicolumn" [V.list ((sortP ps).map fun p => V.list [.str p.1, .str [], .bool p.2.1, .bool p.2.2]), .meth (cs "self.modpkglink")]
  call "self.bigsection" [dir, st "index", c]
def indexA (dir : V) (sh : Option V) : M V := index dir (dflt sh .none)
/-- A name with a surrogate is left out and hides nothing. -/
def IndexStep (sh : V) (w : World) (y : R V) (p : V) (a : List Pkg × D) (s : S) (K : List Pkg × D → S → Prop) : Prop := IsPkg p s y fun n b => ((∃ c ∈ n, 0xD800 ≤ c ∧ c ≤ 0xDFFF) → K a s) ∧ ((¬∃ c ∈ n, 0xD800 ≤ c ∧ c ≤ 0xDFFF) →
  (sh = .none → ∀ d, PutD a.2 (.str n) (.int 1) d → K (a.1 ++ [(n, b, hasKey a.2 (.str n))], d) s) ∧
  (¬sh = .none → On (w.ask "in" [.str n, sh] s) y fun h s => On (w.ask "setitem" [sh, .str n, .int 1] s) y fun _ s => K (a.1 ++ [(n, b, h.truth)], a.2) s))
theorem indexStep_iff {sh w y p a s} {K : List Pkg × D → S → Prop} {k : List Pkg × D → S → R V} (h : ∀ a s, K a s ↔ y = k a s) : IndexStep sh w y p a s K ↔ y = Then (indexStep sh p a w s) k := by
  have e : ∀ n : T, (∃ c ∈ n, 0xD800 ≤ c ∧ c ≤ 0xDFFF) ↔ n.any surr = true := fun n => by simp [List.any_eq_true, surr]
  unfold indexStep IndexStep; simp only [bind_run, ask_run, ite_run, then_then, then_ite, pure_run, then_ok, the_iff fun _ => putD_iff, e]
  exact pkgOf_iff fun _ _ => if_iff (h _ _) (if_iff (h _ _) (on_iff fun _ _ => on_iff fun _ _ => h _ _))
def IndexAt (dir sh : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "pkgutil.iter_modules" [V.list [dir]] s) y fun l s => IsList l s y fun l => Fold (IndexStep sh w y) (fun (a : List Pkg × D) s => ∀ r, SortedP a.1 r →
  On (w.ask "self.multicolumn" [V.list (r.map fun p => V.list [.str p.1, .str [], .bool p.2.1, .bool p.2.2]), .meth (cs "self.modpkglink")] s) y fun c s => y = w.ask "self.bigsection" [dir, .str (cs "index"), c] s) l ([], []) s
theorem index_iff {d sh w s y} : IndexAt d sh w s y ↔ y = index d sh w s := by
  unfold index IndexAt; simp only [bind_run, ask_run, the_iff fun _ => sortedP_iff]
  exact on_iff fun _ _ => isList_iff fun _ => fold_iff (P := IndexStep _ w y) (f := indexStep _) (fun _ _ _ _ _ h => indexStep_iff h) (fun _ _ => on_iff fun _ _ => Iff.rfl) _ _ _
end PyLean.TextLibs.Pdb.Out.Dt.Pd
