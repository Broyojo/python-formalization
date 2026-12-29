import PyLean.TextLibs.Xs.Markup

/-! Lib/xmlrpc/server.py: ServerHTMLDoc.docroutine (:748-775) and docserver (:777-800), and XMLRPCDocGenerator.generate_html_documentation (:847-896), with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os

/-! ### docroutine -/
/-- `v or w` -/
def orV (v u : V) : M V := do ifV v (return v) (return u)
def OrV (v u : V) (w : World) (s : S) (y : R V) : Prop := IfV v w s y (fun s => y = (.ok v, s)) fun s => y = (.ok u, s)
theorem orV_iff {v u w s y} : OrV v u w s y ↔ y = orV v u w s := ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl
/-- `cl and cl.__name__ or ''` -/
def className (cl : V) : M V := do ifV cl (do orV (← method ".__name__" cl []) (st "")) (return st "")
def ClassName (cl : V) (w : World) (s : S) (y : R V) : Prop := IfV cl w s y (fun s => Got (Method ".__name__" cl [] [] w s) y fun n s => OrV n (st "") w s y) fun s => y = (.ok (st ""), s)
theorem className_iff {c w s y} : ClassName c w s y ↔ y = className c w s := ifV_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => orV_iff) fun _ => Iff.rfl
/-- `str(signature(object))` of what can be called, else `(...)` -/
def argsOf (object : V) : M V := do if (← canCall object) = true then return .str (← strM (← call "signature" [object])) else return st "(...)"
def ArgsOf (object : V) (w : World) (s : S) (y : R V) : Prop := Got (CanCall object w s) y fun b s => (b = true → On (w.ask "signature" [object] s) y fun r s => Str r w s y fun t s => y = (.ok (.str t), s)) ∧ (¬b = true → y = (.ok (st "(...)"), s))
theorem argsOf_iff {o w s y} : ArgsOf o w s y ↔ y = argsOf o w s := by
  unfold argsOf; rw [bind_run]
  exact got_iff (fun _ => canCall_iff) fun _ _ => by rw [ite_run]; exact if_iff (by simp only [bind_run]; exact on_iff fun _ _ => str_iff fun _ _ => Iff.rfl) Iff.rfl
/-- The arguments and the documentation of a method -/
def told2 (object spec : V) : M (V × V) := isA (tupleOf object).isSome object (cls "tuple")
  (do let a ← orV (← itemOf object (.int 0)) spec; let d ← orV (← itemOf object (.int 1)) (st ""); return (a, d)) (do return (spec, ← call "getdoc" [object]))
def Told2 (object spec : V) (w : World) (s : S) (y : R (V × V)) : Prop := IsA (tupleOf object).isSome object (cls "tuple") w s y
  (fun s => Got (ItemOfAt object (.int 0) w s) y fun a s => Got (OrV a spec w s) y fun a s => Got (ItemOfAt object (.int 1) w s) y fun d s => Got (OrV d (st "") w s) y fun d s => y = (.ok (a, d), s))
  fun s => On (w.ask "getdoc" [object] s) y fun d s => y = (.ok (spec, d), s)
theorem told2_iff {o a w s y} : Told2 o a w s y ↔ y = told2 o a w s := isA_iff
  (fun _ => by simp only [bind_run]; exact got_iff (fun _ => itemOf_iff) fun _ _ => got_iff (fun _ => orV_iff) fun _ _ => got_iff (fun _ => itemOf_iff) fun _ _ => got_iff (fun _ => orV_iff) fun _ _ => Iff.rfl)
  fun _ => by rw [bind_run]; exact on_iff fun _ _ => Iff.rfl
/-- `'a%sb' % v` -/
def fill1 (a : String) (v : V) (b : String) : M V := do return .str (cs a ++ ((← Dt.pctM strM v) ++ cs b))
def Fill1 (a : String) (v : V) (b : String) (w : World) (s : S) (y : R V) : Prop := Dt.PctAt (fun v K => Str v w s y K) v s y fun t s => y = (.ok (.str (cs a ++ (t ++ cs b))), s)
theorem fill1_iff {a v b w s y} : Fill1 a v b w s y ↔ y = fill1 a v b w s := by
  unfold fill1; rw [bind_run]; exact Dt.pctM_iff (f := strM) (F := fun v K => Str v w s y K) (fun _ _ _ h => str_iff h) fun _ _ => Iff.rfl
/-- `doc and 'a%sb' % doc` -/
def wrapped (a : String) (v : V) (b : String) : M V := do ifV v (fill1 a v b) (return v)
def Wrapped (a : String) (v : V) (b : String) (w : World) (s : S) (y : R V) : Prop := IfV v w s y (Fill1 a v b w · y) fun s => y = (.ok v, s)
theorem wrapped_iff {a v b w s y} : Wrapped a v b w s y ↔ y = wrapped a v b w s := ifV_iff (fun _ => fill1_iff) fun _ => Iff.rfl
def pre : V := cls "self.preformat"
/-- `'<a name="%s"><strong>%s</strong></a>' % (self.escape(anchor), self.escape(name))`, which is compiled as an f-string: the text of the first is made before the second is escaped (Python/ast_preprocess.c:319-360). -/
def titleOf (a name : V) : M V := do
  let a ← strM (← call "self.escape" [a])
  let n ← strM (← call "self.escape" [name])
  return .str (cs "<a name=\"" ++ (a ++ (cs "\"><strong>" ++ (n ++ cs "</strong></a>"))))
def TitleOf (a name : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self.escape" [a] s) y fun a s => Str a w s y fun a s => On (w.ask "self.escape" [name] s) y fun n s => Str n w s y fun n s =>
  y = (.ok (.str (cs "<a name=\"" ++ (a ++ (cs "\"><strong>" ++ (n ++ cs "</strong></a>"))))), s)
theorem titleOf_iff {a n w s y} : TitleOf a n w s y ↔ y = titleOf a n w s := by unfold titleOf; simp only [bind_run]; exact on_iff fun _ _ => str_iff fun _ _ => on_iff fun _ _ => str_iff fun _ _ => Iff.rfl
def routine (object name funcs classes methods cl : V) : M V := do
  let c ← className cl
  let a ← addM (← addM c (st "-")) name
  let title ← titleOf a name
  let spec ← argsOf object
  let (spec, doc) ← told2 object spec
  let decl ← addM (← addM title spec) (st "")
  let d ← call "self.markup" [doc, pre, funcs, classes, methods]
  let d ← wrapped "<dd><tt>" d "</tt></dd>"
  return .str (cs "<dl><dt>" ++ ((← strM decl) ++ (cs "</dt>" ++ ((← strM d) ++ cs "</dl>\n"))))
/-- The anchor is the name of the class, when there is one, a -, and the name. The arguments are those of the signature, or (...); a tuple gives its first member for them, when this is true, and its second for the documentation, and getdoc is not asked. -/
def RoutineAt (object name funcs classes methods cl : V) (w : World) (s : S) (y : R V) : Prop := Got (ClassName cl w s) y fun c s => Got (AddAt c (st "-") w s) y fun a s => Got (AddAt a name w s) y fun a s =>
  Got (TitleOf a name w s) y fun title s => Got (ArgsOf object w s) y fun spec s => Got (Told2 object spec w s) y fun p s => Got (AddAt title p.1 w s) y fun decl s => Got (AddAt decl (st "") w s) y fun decl s =>
  On (w.ask "self.markup" [p.2, cls "self.preformat", funcs, classes, methods] s) y fun d s => Got (Wrapped "<dd><tt>" d "</tt></dd>" w s) y fun d s => Str decl w s y fun decl s => Str d w s y fun d s =>
  y = (.ok (.str (cs "<dl><dt>" ++ (decl ++ (cs "</dt>" ++ (d ++ cs "</dl>\n"))))), s)
theorem routine_iff {o n f c m cl w s y} : RoutineAt o n f c m cl w s y ↔ y = routine o n f c m cl w s := by
  unfold routine; simp only [bind_run]
  exact got_iff (fun _ => className_iff) fun _ _ => got_iff (fun _ => add_iff) fun _ _ => got_iff (fun _ => add_iff) fun _ _ => got_iff (fun _ => titleOf_iff) fun _ _ => got_iff (fun _ => argsOf_iff) fun _ _ => got_iff (fun _ => told2_iff) fun _ _ =>
    got_iff (fun _ => add_iff) fun _ _ => got_iff (fun _ => add_iff) fun _ _ => on_iff fun _ _ => got_iff (fun _ => wrapped_iff) fun _ _ => str_iff fun _ _ => str_iff fun _ _ => Iff.rfl

/-! ### docserver -/
/-- `methods.items()`: the pairs of a dict; the answer of an object has the mark of a missing shape. -/
def pairsM (v : V) : M (List (V × V)) := match pairsOf v with | some l => return l | none => if known v = true then raise (attrX v "items") else raise badShape
def PairsAt {β : Type} (v : V) (s : S) (y : R β) (K : List (V × V) → Prop) : Prop := (∀ l, pairsOf v = some l → K l) ∧ (pairsOf v = none → (known v = true → y = (.error (attrX v "items"), s)) ∧ (¬known v = true → y = (.error badShape, s)))
theorem pairsM_iff {β : Type} {v w s} {y : R β} {K : List (V × V) → Prop} {k : List (V × V) → S → R β} (h : ∀ l, K l ↔ y = k l s) : PairsAt v s y K ↔ y = Then (pairsM v w s) k := by
  refine (optR_iff (p := fun l => k l s) h (if_iff Iff.rfl Iff.rfl)).trans (iff_of_eq (congrArg (y = ·) ?_))
  unfold pairsM; cases pairsOf v with
  | some l => rfl
  | none => dsimp only; simp only [ite_run, then_ite]; rfl
/-- `d[k] = v` of a dict of the function itself -/
def putD (k v : V) (d : List (V × V)) : M (List (V × V)) := do let _ ← hashAs "dict key" k; fun _ s => (.ok (store (keyText s) k v d), s)
def PutD (k v : V) (d : List (V × V)) (w : World) (s : S) (y : R (List (V × V))) : Prop := Got (HashAs "dict key" k w s) y fun _ s => ∀ r, StoreAt (keyText s) d k v r → y = (.ok r, s)
theorem putD_iff {k v d w s y} : PutD k v d w s y ↔ y = putD k v d w s := by unfold putD; rw [bind_run]; exact got_iff (fun _ => hashAs_iff) fun _ _ => all_store
/-- `d[k]` -/
def getD (k : V) (d : List (V × V)) : M V := do
  let _ ← hashAs "dict key" k
  fun w s => match findIn s k d with | some v => (.ok v, s) | none => keyErr k w s
def GetD (k : V) (d : List (V × V)) (w : World) (s : S) (y : R V) : Prop := Got (HashAs "dict key" k w s) y fun _ s => FindIn s k d (fun v => y = (.ok v, s)) (Dt.Repr k w s y fun t s => y = (.error (builtinX "KeyError" ["LookupError"] t), s))
theorem keyErr_iff {k w s} {y : R V} : Dt.Repr k w s y (fun t s => y = (.error (builtinX "KeyError" ["LookupError"] t), s)) ↔ y = keyErr k w s := by unfold keyErr; rw [bind_run]; exact Dt.repr_iff fun _ _ => Iff.rfl
theorem getD_iff {k d w s y} : GetD k d w s y ↔ y = getD k d w s := by
  unfold getD; rw [bind_run]
  exact got_iff (fun _ => hashAs_iff) fun _ s => findIn_iff (p := fun v => (.ok v, s)) (q := keyErr k w s) (fun _ => Iff.rfl) keyErr_iff
/-- `fdict[key] = '#-' + key; fdict[value] = fdict[key]` for each pair -/
def anchors : List (V × V) → List (V × V) → M (List (V × V))
  | [], d => return d
  | (k, v) :: l, d => do
    let a ← addM (st "#-") k
    let d ← putD k a d
    let a ← getD k d
    anchors l (← putD v a d)
def Anchors (w : World) (y : R (List (V × V))) : List (V × V) → List (V × V) → S → Prop
  | [], d, s => y = (.ok d, s)
  | (k, v) :: l, d, s => Got (AddAt (st "#-") k w s) y fun a s => Got (PutD k a d w s) y fun d s => Got (GetD k d w s) y fun a s => Got (PutD v a d w s) y fun d s => Anchors w y l d s
theorem anchors_iff {w y} : ∀ l d s, Anchors w y l d s ↔ y = anchors l d w s
  | [], _, _ => Iff.rfl
  | (k, v) :: l, d, s => by
    unfold Anchors anchors; simp only [bind_run]
    exact got_iff (fun _ => add_iff) fun _ _ => got_iff (fun _ => putD_iff) fun _ _ => got_iff (fun _ => getD_iff) fun _ _ => got_iff (fun _ => putD_iff) fun _ _ => anchors_iff l _ _
def pairV (p : V × V) : V := Dt.tupleV [p.1, p.2]
def insP (p : T × V) : List (T × V) → List (T × V) | [] => [p] | q :: l => if p.1 < q.1 then p :: q :: l else q :: insP p l
theorem insP_perm {p} : ∀ l, (insP p l).Perm (p :: l)
  | [] => .refl _
  | q :: l => by unfold insP; split; · exact .refl _
                 · exact ((insP_perm l).cons q).trans (.swap ..)
theorem insP_up {p : T × V} : ∀ {l : List (T × V)}, l.Pairwise (fun a b => a.1 < b.1) → (∀ q ∈ l, p.1 ≠ q.1) → (insP p l).Pairwise fun a b => a.1 < b.1
  | [], _, _ => by simp [insP]
  | q :: l, h, n => by
    have h' := List.pairwise_cons.1 h
    unfold insP; split
    · rename_i lt
      refine List.pairwise_cons.2 ⟨fun x hx => ?_, h⟩
      rcases List.mem_cons.1 hx with r | r
      · rw [r]; exact lt
      · exact List.lt_trans lt (h'.1 x r)
    · rename_i nl
      refine List.pairwise_cons.2 ⟨fun x hx => ?_, insP_up h'.2 fun x hx => n x (List.mem_cons_of_mem _ hx)⟩
      rcases List.mem_cons.1 ((insP_perm l).mem_iff.1 hx) with r | r
      · rw [r]; rcases List.le_iff_lt_or_eq.1 (List.not_lt.1 nl) with k | k
        · exact k
        · exact absurd k.symm (n q (List.mem_cons_self ..))
      · exact h'.1 x r
/-- The pairs whose keys are all texts -/
def texts2 : List (V × V) → Option (List (T × V)) | [] => some [] | (.str t, v) :: l => (texts2 l).map ((t, v) :: ·) | _ => none
def back (p : T × V) : V × V := (.str p.1, p.2)
theorem texts2_iff : ∀ {l : List (V × V)} {ts : List (T × V)}, texts2 l = some ts ↔ l = ts.map back
  | [], ts => by cases ts <;> simp [texts2]
  | (k, v) :: l, ts => by
    cases k with
    | str t => cases ts with
      | nil => simp [texts2]
      | cons u ts =>
        obtain ⟨u, x⟩ := u
        simp only [texts2, Option.map_eq_some_iff, List.cons.injEq, List.map_cons, back, Prod.mk.injEq, V.str.injEq]
        exact ⟨fun ⟨_, h, e, f⟩ => ⟨e, f ▸ texts2_iff.1 h⟩, fun ⟨e, h⟩ => ⟨ts, texts2_iff.2 h, e, rfl⟩⟩
    | _ => cases ts <;> simp [texts2, back]
/-- The members of a list of pairs -/
def pairsIn (v : V) : Option (List (V × V)) := (listOf v).bind fun l => l.mapM fun p => match tupleOf p with | some [k, v] => some (k, v) | _ => none
/-- `sorted(methods.items())` -/
def sortP (l : List (V × V)) : M (List (V × V)) := match texts2 l with
  | some ts => if (ts.map Prod.fst).Nodup then return (ts.foldr insP []).map back else raise badShape
  | none => do match pairsIn (← call "sorted" [V.list (l.map pairV)]) with | some l => return l | none => raise badShape
/-- When the keys are texts, which are all different in a dict, the pairs stand in the order of the keys, and no value is compared; else sorted is asked, which gives a list of pairs. -/
def SortP (l : List (V × V)) (w : World) (s : S) (y : R (List (V × V))) : Prop :=
  (∀ ts : List (T × V), l = ts.map back → ((ts.map Prod.fst).Nodup → ∀ m : List (T × V), m.Perm ts → m.Pairwise (fun a b => a.1 < b.1) → y = (.ok (m.map back), s)) ∧ (¬(ts.map Prod.fst).Nodup → y = (.error badShape, s))) ∧
  ((∀ ts : List (T × V), l ≠ ts.map back) → On (w.ask "sorted" [V.list (l.map pairV)] s) y fun r s => (∀ l, pairsIn r = some l → y = (.ok l, s)) ∧ (pairsIn r = none → y = (.error badShape, s)))
theorem sortP_iff {l w s y} : SortP l w s y ↔ y = sortP l w s := by
  unfold SortP sortP
  cases h : texts2 l with
  | some ts =>
    have e := texts2_iff.1 h
    have perm : ∀ ts : List (T × V), (ts.foldr insP []).Perm ts := fun ts => by
      induction ts with
      | nil => exact .refl _
      | cons a l ih => exact (insP_perm _).trans (ih.cons a)
    have up : ∀ ts : List (T × V), (ts.map Prod.fst).Nodup → (ts.foldr insP []).Pairwise fun a b => a.1 < b.1 := fun ts => by
      induction ts with
      | nil => intro _; exact List.Pairwise.nil
      | cons a l ih =>
        intro n; have n := List.nodup_cons.1 n
        exact insP_up (ih n.2) fun q hq e => n.1 (by rw [e]; exact List.mem_map_of_mem ((perm l).mem_iff.1 hq))
    refine Iff.trans (b := ((ts.map Prod.fst).Nodup → y = (.ok ((ts.foldr insP []).map back), s)) ∧ (¬(ts.map Prod.fst).Nodup → y = (.error badShape, s))) ?_ (by dsimp only; rw [ite_run]; exact if_iff Iff.rfl Iff.rfl)
    refine ⟨fun q => ⟨fun n => (q.1 ts e).1 n _ (perm ts) (up ts n), (q.1 ts e).2⟩, fun q => ⟨fun ts' e' => ?_, fun n => absurd e (n ts)⟩⟩
    have : ts' = ts := Option.some.inj ((texts2_iff.2 e').symm.trans h)
    subst this
    refine ⟨fun n m p u => ?_, q.2⟩
    rw [List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => absurd (List.lt_trans h1 h2) (List.lt_irrefl _)) u (up ts' n) (p.trans (perm ts').symm)]; exact q.1 n
  | none =>
    refine Iff.trans ⟨fun q => q.2 fun ts e => (by rw [texts2_iff.2 e] at h; cases h), fun q => ⟨fun ts e => (by rw [texts2_iff.2 e] at h; cases h), fun _ => q⟩⟩ ?_
    dsimp only; rw [bind_run]
    refine on_iff fun r s => (optR_iff (p := fun l => (.ok l, s)) (fun _ => Iff.rfl) Iff.rfl).trans (iff_of_eq (congrArg (y = ·) ?_))
    cases pairsIn r <;> rfl
/-- `contents.append(self.docroutine(value, key, funcs=fdict))` for each pair -/
def sections (f : V) : List (V × V) → List V → M (List V)
  | [], a => return a
  | (k, v) :: l, a => do sections f l (a ++ [← call "self.docroutine" [v, k] [(cs "funcs", f)]])
def Sections (f : V) (w : World) (y : R (List V)) : List (V × V) → List V → S → Prop
  | [], a, s => y = (.ok a, s)
  | (k, v) :: l, a, s => On (w.ask "self.docroutine" [v, k] s [(cs "funcs", f)]) y fun r s => Sections f w y l (a ++ [r]) s
theorem sections_iff {f w y} : ∀ l a s, Sections f w y l a s ↔ y = sections f l a w s
  | [], _, _ => Iff.rfl
  | (k, v) :: l, a, s => by unfold Sections sections; rw [bind_run]; exact on_iff fun _ _ => sections_iff l _ _
def docServer (server_name docs methods : V) : M V := do
  let l ← pairsM methods
  let f ← anchors l []
  let head ← fill1 "<big><big><strong>" (← call "self.escape" [server_name]) "</strong></big></big>"
  let result ← call "self.heading" [head]
  let d ← call "self.markup" [docs, pre, dictV f]
  let d ← wrapped "<tt>" d "</tt>"
  let result ← addM result (← fill1 "<p>" d "</p>\n")
  let c ← joinM (← sections (dictV f) (← sortP l) [])
  addM result (← call "self.bigsection" [st "Methods", st "functions", c])
/-- A new dict has '#-' and the key for each key and for each value of methods, and goes to markup and docroutine as their funcs. The heading has the escaped name; the paragraph below it the documentation, marked up; then a section has the methods in the order of their names. -/
def DocServerAt (server_name docs methods : V) (w : World) (s : S) (y : R V) : Prop := PairsAt methods s y fun l => Got (fun z => Anchors w z l [] s) y fun f s =>
  On (w.ask "self.escape" [server_name] s) y fun n s => Got (Fill1 "<big><big><strong>" n "</strong></big></big>" w s) y fun head s => On (w.ask "self.heading" [head] s) y fun result s =>
  On (w.ask "self.markup" [docs, cls "self.preformat", dictV f] s) y fun d s => Got (Wrapped "<tt>" d "</tt>" w s) y fun d s => Got (Fill1 "<p>" d "</p>\n" w s) y fun p s => Got (AddAt result p w s) y fun result s =>
  Got (SortP l w s) y fun l s => Got (fun z => Sections (dictV f) w z l [] s) y fun c s => Got (JoinAt c w s) y fun c s => On (w.ask "self.bigsection" [st "Methods", st "functions", c] s) y fun b s => AddAt result b w s y
theorem docServer_iff {n d m w s y} : DocServerAt n d m w s y ↔ y = docServer n d m w s := by
  unfold docServer; simp only [bind_run]
  exact pairsM_iff fun _ => got_iff (fun _ => anchors_iff _ _ _) fun _ _ => on_iff fun _ _ => got_iff (fun _ => fill1_iff) fun _ _ => on_iff fun _ _ => on_iff fun _ _ => got_iff (fun _ => wrapped_iff) fun _ _ => got_iff (fun _ => fill1_iff) fun _ _ =>
    got_iff (fun _ => add_iff) fun _ _ => got_iff (fun _ => sortP_iff) fun _ _ => got_iff (fun _ => sections_iff _ _ _) fun _ _ => got_iff (fun _ => join_iff) fun _ _ => on_iff fun _ _ => add_iff

/-! ### generate_html_documentation -/
def gen : String := "XMLRPCDocGenerator"
/-- `if hasattr(self.instance, n): self.instance.n(name)`, else None -/
def askInstance (n : String) (name : V) : M V := do
  if (← call "hasattr" [← ownA "self.instance" gen, st n]).truth = true then do method n (← ownA "self.instance" gen) [name] else return .none
def AskInstance (n : String) (name : V) (w : World) (s : S) (y : R V) : Prop := Own s "self.instance" gen y fun i => On (w.ask "hasattr" [i, st n] s) y fun h s =>
  (h.truth = true → Own s "self.instance" gen y fun i => Method n i [name] [] w s y) ∧ (¬h.truth = true → y = (.ok .none, s))
theorem askInstance_iff {n k w s y} : AskInstance n k w s y ↔ y = askInstance n k w s := by
  unfold askInstance; simp only [bind_run]
  exact own_iff fun _ => on_iff fun _ _ => by rw [ite_run]; exact if_iff (by rw [bind_run]; exact own_iff fun _ => method_iff) Iff.rfl
/-- `(a, h) != (None, None)`: None is None; any other value is compared, and the second pair only when the first is equal. -/
def someTold (a h : V) : M V := do ifV (← cmpM .eq a .none) (do ifV (← cmpM .eq h .none) (return .bool false) (return .bool true)) (return .bool true)
def SomeTold (a h : V) (w : World) (s : S) (y : R V) : Prop := Got (CmpAt .eq a .none w s) y fun r s => IfV r w s y (fun s => Got (CmpAt .eq h .none w s) y fun r s => IfV r w s y (fun s => y = (.ok (.bool false), s)) fun s => y = (.ok (.bool true), s)) fun s => y = (.ok (.bool true), s)
theorem someTold_iff {a h w s y} : SomeTold a h w s y ↔ y = someTold a h w s := by
  unfold someTold; rw [bind_run]; exact got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl) fun _ => Iff.rfl
/-- What stands for a method of the instance: the pair of what it tells, or the method itself -/
def ofInstance (n : Nat) (name : V) : M V := do
  let a ← askInstance "_get_method_argstring" name
  let h ← askInstance "_methodHelp" name
  if (← someTold a h) = .bool true then return Dt.tupleV [a, h]
  else if (← call "hasattr" [← ownA "self.instance" gen, st "_dispatch"]).truth = true then return Dt.tupleV [a, h]
  else tryX (do resolve n (← ownA "self.instance" gen) name (.bool true)) ["AttributeError"] fun _ => return Dt.tupleV [a, h]
def OfInstance (n : Nat) (name : V) (w : World) (s : S) (y : R V) : Prop := Got (AskInstance "_get_method_argstring" name w s) y fun a s => Got (AskInstance "_methodHelp" name w s) y fun h s => Got (SomeTold a h w s) y fun b s =>
  (b = .bool true → y = (.ok (Dt.tupleV [a, h]), s)) ∧ (¬b = .bool true → Own s "self.instance" gen y fun i => On (w.ask "hasattr" [i, st "_dispatch"] s) y fun d s => (d.truth = true → y = (.ok (Dt.tupleV [a, h]), s)) ∧
    (¬d.truth = true → Tried (fun z => Own s "self.instance" gen z fun i => ResolveAt n i name (.bool true) w s z) ["AttributeError"] y (fun _ s => y = (.ok (Dt.tupleV [a, h]), s)) fun m s => y = (.ok m, s)))
theorem ofInstance_iff {n k w s y} : OfInstance n k w s y ↔ y = ofInstance n k w s := by
  unfold ofInstance; simp only [bind_run]
  refine got_iff (fun _ => askInstance_iff) fun _ _ => got_iff (fun _ => askInstance_iff) fun _ _ => got_iff (fun _ => someTold_iff) fun _ _ => ?_
  rw [ite_run]; refine if_iff Iff.rfl ?_
  simp only [bind_run]; refine own_iff fun _ => on_iff fun _ _ => ?_
  rw [ite_run]; refine if_iff Iff.rfl ?_
  rw [try_run]; exact tried_iff (fun _ => by rw [bind_run]; exact own_iff fun _ => resolve_iff) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
def noInstanceX : X := builtinX "AssertionError" [] (cs "Could not find method in self.functions and no instance installed")
def oneMethod (n : Nat) (name : V) : M V := do
  match ← getIn "self.funcs" gen name with
  | some _ => match ← getIn "self.funcs" gen name with
    | some f => return f
    | none => keyErr name
  | none => do if (← ownA "self.instance" gen) = .none then raise noInstanceX else ofInstance n name
def OneMethod (n : Nat) (name : V) (w : World) (s : S) (y : R V) : Prop := Got (GetIn "self.funcs" gen name w s) y fun o s =>
  (∀ f, o = some f → Got (GetIn "self.funcs" gen name w s) y fun o s => (∀ f, o = some f → y = (.ok f, s)) ∧ (o = none → Dt.Repr name w s y fun t s => y = (.error (builtinX "KeyError" ["LookupError"] t), s))) ∧
  (o = none → Own s "self.instance" gen y fun i => (i = .none → y = (.error noInstanceX, s)) ∧ (¬i = .none → OfInstance n name w s y))
theorem oneMethod_iff {n k w s y} : OneMethod n k w s y ↔ y = oneMethod n k w s := by
  unfold oneMethod; rw [bind_run]
  refine got_iff (fun _ => getIn_iff) fun o s => ?_
  cases o with
  | some f =>
    refine Iff.trans ⟨fun q => q.1 f rfl, fun q => ⟨fun _ _ => q, fun e => by cases e⟩⟩ ?_
    dsimp only; rw [bind_run]
    refine got_iff (fun _ => getIn_iff) fun o s => ?_
    cases o with
    | some f => exact ⟨fun q => q.1 f rfl, fun q => ⟨fun _ e => (by cases e; exact q), fun e => by cases e⟩⟩
    | none => exact Iff.trans ⟨fun q => q.2 rfl, fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩ keyErr_iff
  | none =>
    refine Iff.trans ⟨fun q => q.2 rfl, fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩ ?_
    dsimp only; rw [bind_run]
    exact own_iff fun _ => by rw [ite_run]; exact if_iff Iff.rfl ofInstance_iff
def addMethod (n : Nat) (name : V) (l : List (V × V)) : M (List (V × V)) := do putD name (← oneMethod n name) l
def AddMethod (n : Nat) (w : World) (name : V) (l : List (V × V)) (s : S) (y : R (List (V × V))) : Prop := Got (OneMethod n name w s) y fun m s => PutD name m l w s y
theorem addMethod_iff {n k l w s y} : AddMethod n w k l s y ↔ y = addMethod n k l w s := by unfold addMethod; rw [bind_run]; exact got_iff (fun _ => oneMethod_iff) fun _ _ => putD_iff
def generate (n : Nat) : M V := do
  let l ← forA (← call "self.system_listMethods") (addMethod n) n []
  let name ← ownA "self.server_name" gen
  let docs ← ownA "self.server_documentation" gen
  let d ← call "ServerHTMLDoc().docserver" [name, docs, dictV l]
  let t ← call "html.escape" [← ownA "self.server_title" gen]
  call "ServerHTMLDoc().page" [t, d]
/-- Each name of system_listMethods is a key of a new dict: its value is the function of self.funcs; or, of the instance, the pair of what _get_method_argstring and _methodHelp give, each None when there is no such method; or, when both are None and there is no _dispatch, the method itself. The page has the escaped title, and what docserver of a new ServerHTMLDoc makes of the name, the documentation and this dict. -/
def GenerateAt (n : Nat) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self.system_listMethods" [] s) y fun l s => Got (ForA l (AddMethod n w) n [] w s) y fun l s =>
  Own s "self.server_name" gen y fun name => Own s "self.server_documentation" gen y fun docs => On (w.ask "ServerHTMLDoc().docserver" [name, docs, dictV l] s) y fun d s =>
  Own s "self.server_title" gen y fun t => On (w.ask "html.escape" [t] s) y fun t s => y = w.ask "ServerHTMLDoc().page" [t, d] s
theorem generate_iff {n w s y} : GenerateAt n w s y ↔ y = generate n w s := by
  unfold generate; simp only [bind_run]
  exact on_iff fun _ _ => got_iff (fun _ => forA_iff (Body := AddMethod n w) (body := addMethod n) fun _ _ _ _ => addMethod_iff) fun _ _ => own_iff fun _ => own_iff fun _ => on_iff fun _ _ => own_iff fun _ => on_iff fun _ _ => Iff.rfl
theorem ofInstance_le {n k} : Le (ofInstance n k) (ofInstance (n + 1) k) := by
  unfold ofInstance
  refine le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_ite (le_refl _) (le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_ite (le_refl _) ?_)
  exact le_try (by decide +kernel) (le_bind (le_refl _) fun _ => resolve_le) fun _ => le_refl _
theorem addMethod_le {n k l} : Le (addMethod n k l) (addMethod (n + 1) k l) := by
  unfold addMethod oneMethod
  refine le_bind (le_bind (le_refl _) fun o => ?_) fun _ => le_refl _
  cases o with
  | some f => exact le_refl _
  | none => exact le_bind (le_refl _) fun _ => le_ite (le_refl _) ofInstance_le
theorem generate_settled : Settled generate := settled fun n => by
  unfold generate
  exact le_bind (le_refl _) fun _ => le_bind (forA_le fun _ _ => addMethod_le) fun _ => le_refl _
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
