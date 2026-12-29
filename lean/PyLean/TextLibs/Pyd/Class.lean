import PyLean.TextLibs.Pyd.Pages

/-! Lib/pydoc.py: HTMLDoc.docclass (:910-1065), with its law. The other functions of the module and the methods of self are calls; those of self give texts. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- What docclass gets behind the class -/
structure Cls (α : Type) where
  name : α
  mod : α
  funcs : α
  classes : α
def Cls.fill (a : Cls (Option V)) : Cls V := ⟨dflt a.name .none, dflt a.mod .none, dflt a.funcs noDict, dflt a.classes noDict⟩

/-! ### The attributes (:986-1009) -/
def shownStep (o x : V) (a : List V) : M (List V) := do
  let (n, _, _, _) ← quad x
  if (← call "visiblename" [n] [(cs "obj", o)]).truth = true then return a ++ [x] else return a
def ShownStep (o : V) (w : World) (y : R V) (x : V) (a : List V) (s : S) (K : List V → S → Prop) : Prop := IsQuad x s y fun n _ _ _ => On (w.ask "visiblename" [n] s [(cs "obj", o)]) y fun b s => (b.truth = true → K (a ++ [x]) s) ∧ (¬b.truth = true → K a s)
theorem shownStep_iff {o w y x a s} {K : List V → S → Prop} {k : List V → S → R V} (h : ∀ a s, K a s ↔ y = k a s) : ShownStep o w y x a s K ↔ y = Then (shownStep o x a w s) k := by
  unfold shownStep; simp only [bind_run, ask_run, ite_run, then_then, then_ite, pure_run, then_ok]; exact quad_iff fun _ _ _ _ => on_iff fun _ _ => if_iff (h _ _) (h _ _)
/-- `hash(v)`: an object is asked; a tuple asks its members in order; lists and dicts have none. all_: v is what stands in a tuple. -/
def hashV : Bool → V → M V
  | true, .nil => return .none
  | true, .cons a r => do let _ ← hashV false a; hashV true r
  | false, .cons h r => if h = .meth (cs "tuple") then hashV true r else raise (typeX (cs "unhashable type: 'list'"))
  | false, .nil => raise (typeX (cs "unhashable type: 'list'"))
  | false, .dict _ => raise (typeX (cs "unhashable type: 'dict'"))
  | false, .obj n => call "hash" [.obj n]
  | _, _ => return .none
/-- `mdict[value] = anchor` with `except TypeError: pass` -/
def anchorValue (v anchor : V) (d : D) : M D := tryElse (hashV false v) ["TypeError"] (return d) fun _ => return putD d v anchor
def anchorStep (o : V) (name : T) (x : V) (d : D) : M D := do
  let (k, _, _, v) ← quad x
  let k ← text k
  let anchor : V := .str (35 :: (name ++ 45 :: k))
  tryElse (call "getattr" [o, .str name]) ["Exception"] (anchorValue v anchor (putD d (.str k) anchor)) fun v => anchorValue v anchor (putD d (.str k) anchor)
def HashAt (w : World) : Bool → V → S → R V → Prop
  | true, .cons a r, s, y => Step (HashAt w false a s) y fun _ s => HashAt w true r s y
  | true, _, s, y => y = (.ok .none, s)
  | false, .cons h r, s, y => (h = .meth (cs "tuple") → HashAt w true r s y) ∧ (¬h = .meth (cs "tuple") → y = (.error (typeX (cs "unhashable type: 'list'")), s))
  | false, .nil, s, y => y = (.error (typeX (cs "unhashable type: 'list'")), s)
  | false, .dict _, s, y => y = (.error (typeX (cs "unhashable type: 'dict'")), s)
  | false, .obj n, s, y => y = w.ask "hash" [.obj n] s
  | false, _, s, y => y = (.ok .none, s)
theorem hash_iff {w} : ∀ (v : V) (b : Bool) (s : S) (y : R V), HashAt w b v s y ↔ y = hashV b v w s
  | .cons a r, true, s, y => by unfold HashAt hashV; rw [bind_run]; exact step_iff (hash_iff a false s) fun _ _ => hash_iff r true _ _
  | .cons a r, false, s, y => by unfold HashAt hashV; rw [ite_run]; exact if_iff (hash_iff r true _ _) Iff.rfl
  | .nil, b, s, y => by cases b <;> exact Iff.rfl
  | .none, b, s, y => by cases b <;> exact Iff.rfl
  | .bool _, b, s, y => by cases b <;> exact Iff.rfl
  | .int _, b, s, y => by cases b <;> exact Iff.rfl
  | .str _, b, s, y => by cases b <;> exact Iff.rfl
  | .meth _, b, s, y => by cases b <;> exact Iff.rfl
  | .obj _, b, s, y => by cases b <;> exact Iff.rfl
  | .dict _, b, s, y => by cases b <;> exact Iff.rfl
def AnchorValue (v anchor : V) (d : D) (w : World) (s : S) (y : R V) (K : D → S → Prop) : Prop := Tried (HashAt w false v s) ["TypeError"] y (fun _ s => K d s) fun _ s => ∀ e, PutD d v anchor e → K e s
theorem anchorValue_iff {v c d w s y} {K : D → S → Prop} {k : D → S → R V} (h : ∀ a s, K a s ↔ y = k a s) : AnchorValue v c d w s y K ↔ y = Then (anchorValue v c d w s) k := by
  unfold anchorValue AnchorValue; simp only [tryElse_run, then_else, pure_run, then_ok, the_iff fun _ => putD_iff]
  exact tried_iff (fun _ => hash_iff _ _ _ _) (fun _ _ => h _ _) fun _ _ => h _ _
/-- The key gets the anchor, and so does a value that can be hashed: what the class has under its own name (not under the key), or, when there is nothing, the value of the attribute. -/
def AnchorStep (o : V) (name : T) (w : World) (y : R V) (x : V) (d : D) (s : S) (K : D → S → Prop) : Prop := IsQuad x s y fun k _ _ v => IsText k s y fun k => ∀ e, PutD d (.str k) (.str (cs "#" ++ (name ++ (cs "-" ++ k)))) e →
  Or (w.ask "getattr" [o, .str name] s) ["Exception"] y (fun _ s => AnchorValue v (.str (cs "#" ++ (name ++ (cs "-" ++ k)))) e w s y K) fun v s => AnchorValue v (.str (cs "#" ++ (name ++ (cs "-" ++ k)))) e w s y K
theorem anchorStep_iff {o n w y x d s} {K : D → S → Prop} {k : D → S → R V} (h : ∀ a s, K a s ↔ y = k a s) : AnchorStep o n w y x d s K ↔ y = Then (anchorStep o n x d w s) k := by
  unfold anchorStep AnchorStep; simp only [bind_run, ask_run, tryElse_run, then_then, then_else, the_iff fun _ => putD_iff]
  exact quad_iff fun _ _ _ _ => isText_iff fun _ => or_iff (fun _ _ => anchorValue_iff h) fun _ _ => anchorValue_iff h

/-! ### The groups (:1011-1040) -/
def clsOf (x : V) : V := match x.members with | some [_, _, c, _] => c | _ => .none
def kindIs (k : String) (x : V) : Bool := match x.members with | some [_, .str t, _, _] => decide (t = cs k) | _ => false
/-- The classes one after the other, each with the attributes that it has: those of the mro, and then the class of the first attribute that is left -/
def rounds : Nat → List V → List V → List (V × List V)
  | 0, _, _ => []
  | n + 1, mro, l => if l = [] then [] else
    let c := mro.head?.getD (clsOf (l.headD .none))
    (c, l.filter fun x => decide (clsOf x = c)) :: rounds n mro.tail (l.filter fun x => !decide (clsOf x = c))
/-- Until no attribute is left, each round takes the next class of the mro, or that of the first attribute, and all attributes of this class. -/
def Rounds : List V → List V → List (V × List V) → Prop
  | _, l, [] => l = []
  | mro, l, (c, m) :: r => l ≠ [] ∧ (∀ d, mro.head? = some d → c = d) ∧ (mro = [] → ∀ x, l.head? = some x → c = clsOf x) ∧ m = l.filter (fun x => decide (clsOf x = c)) ∧ Rounds mro.tail (l.filter fun x => !decide (clsOf x = c)) r
theorem rounds_iff : ∀ (n : Nat) (mro l : List V) (r), mro.length + l.length ≤ n → (Rounds mro l r ↔ r = rounds n mro l)
  | 0, mro, l, r, h => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    cases r with
    | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | cons x r => exact ⟨fun q => absurd rfl q.1, fun q => by cases q⟩
  | n + 1, mro, l, r, h => by
    unfold rounds
    by_cases e : l = []
    · subst e; rw [if_pos rfl]
      cases r with
      | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
      | cons x r => exact ⟨fun q => absurd rfl q.1, fun q => by cases q⟩
    · rw [if_neg e]
      obtain ⟨x, l', rfl⟩ := List.exists_cons_of_ne_nil e
      have hc : ∀ c, ((∀ d, mro.head? = some d → c = d) ∧ (mro = [] → ∀ z, (x :: l').head? = some z → c = clsOf z)) ↔ c = mro.head?.getD (clsOf ((x :: l').headD .none)) := fun c => by
        cases mro with
        | nil => simp
        | cons d m => simp
      have hl : mro.tail.length + ((x :: l').filter fun z => !decide (clsOf z = mro.head?.getD (clsOf ((x :: l').headD .none)))).length ≤ n := by
        cases mro with
        | nil =>
          have : ((x :: l').filter fun z => !decide (clsOf z = clsOf x)).length ≤ l'.length := by rw [List.filter_cons_of_neg (by simp)]; exact List.length_filter_le _ _
          exact Nat.le_trans (Nat.add_le_add_left this 0) (by simp only [List.length_nil, List.length_cons] at h; omega)
        | cons d m =>
          have := List.length_filter_le (fun z => !decide (clsOf z = d)) (x :: l')
          exact Nat.le_trans (Nat.add_le_add_left this m.length) (by simp only [List.length_cons] at h ⊢; omega)
      cases r with
      | nil => exact ⟨fun q => absurd q e, fun q => by cases q⟩
      | cons y r =>
        obtain ⟨c, m⟩ := y
        constructor
        · rintro ⟨_, h1, h2, h3, h4⟩
          have := (hc c).1 ⟨h1, h2⟩; subst this
          rw [h3, (rounds_iff n _ _ r hl).1 h4]
        · intro q
          simp only [List.cons.injEq, Prod.mk.injEq] at q
          obtain ⟨⟨rfl, h3⟩, h4⟩ := q
          exact ⟨e, ((hc _).2 rfl).1, ((hc _).2 rfl).2, h3, (rounds_iff n _ _ r hl).2 h4⟩
/-- The text so far, and whether a rule is needed in front of the next section -/
abbrev Page := T × Bool
def ruled (c : Page) : T := c.1 ++ if c.2 = true then cs "<hr>\n" else []
def group (f : V → T → M T) (msg : T) (kind : String) (l : List V) (c : Page) : M Page :=
  if l.filter (kindIs kind) = [] then return c else do
    let t ← fold f (l.filter (kindIs kind)) (ruled c ++ msg)
    return (t, true)
/-- The attributes of the kind, when there are any, under the message; a rule parts them from what is above. -/
def Group (P : V → T → S → (T → S → Prop) → Prop) (msg : T) (kind : String) (l : List V) (c : Page) (s : S) (K : Page → S → Prop) : Prop :=
  ∀ m, m = l.filter (fun x => match x.members with | some [_, .str t, _, _] => decide (t = cs kind) | _ => false) → (m = [] → K c s) ∧ (¬m = [] → ∀ r, (c.2 = true → r = cs "<hr>\n") ∧ (¬c.2 = true → r = []) → Fold P (fun t s => K (t, true) s) m (c.1 ++ r ++ msg) s)
theorem group_iff {P : V → T → S → (T → S → Prop) → Prop} {f msg kind l c w s} {y : R V} {K : Page → S → Prop} {k : Page → S → R V}
    (hP : ∀ x a s (K : T → S → Prop) (k : T → S → R V), (∀ a s, K a s ↔ y = k a s) → (P x a s K ↔ y = Then (f x a w s) k)) (h : ∀ a s, K a s ↔ y = k a s) : Group P msg kind l c s K ↔ y = Then (group f msg kind l c w s) k := by
  have e : ∀ {c : Prop} [Decidable c] {a b r : T}, ((c → r = a) ∧ (¬c → r = b)) ↔ r = if c then a else b := fun {c} _ {a b r} => by by_cases h : c <;> simp [h]
  unfold group Group ruled; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok, forall_eq, the_iff fun _ => e]
  exact if_iff (h _ _) (fold_iff hP (fun _ _ => h _ _) _ _ _)
/-- :955-971 -/
def spillStep (o md : V) (a : Cls V) (x : V) (c : T) : M T := do
  let (n, _, home, v) ← quad x
  let t ← tryElse (call "getattr" [o, n]) ["Exception"] (told "self.docdata" [v, n, a.mod]) fun v => told "self.document" [v, n, a.mod, a.funcs, a.classes, md, o, home]
  return c ++ (t ++ [10])
/-- An attribute that cannot be had is shown as data. -/
def SpillStep (o md : V) (a : Cls V) (w : World) (y : R V) (x : V) (c : T) (s : S) (K : T → S → Prop) : Prop := IsQuad x s y fun n _ home v => Or (w.ask "getattr" [o, n] s) ["Exception"] y
  (fun _ s => Told "self.docdata" [v, n, a.mod] w s y fun t s => K (c ++ (t ++ cs "\n")) s) fun v s => Told "self.document" [v, n, a.mod, a.funcs, a.classes, md, o, home] w s y fun t s => K (c ++ (t ++ cs "\n")) s
theorem spillStep_iff {o m a w y x c s} {K : T → S → Prop} {k : T → S → R V} (h : ∀ a s, K a s ↔ y = k a s) : SpillStep o m a w y x c s K ↔ y = Then (spillStep o m a x c w s) k := by
  unfold spillStep; simp only [bind_run, ask_run, tryElse_run, then_then, then_else, pure_run, then_ok]
  exact quad_iff fun _ _ _ _ => or_iff (fun _ _ => told_iff_ fun _ _ => h _ _) fun _ _ => told_iff_ fun _ _ => h _ _
/-- :973-981 -/
def descStep (a : Cls V) (x : V) (c : T) : M T := do
  let (n, _, _, v) ← quad x
  let t ← told "self.docdata" [v, n, a.mod]
  return c ++ t
def DescStep (a : Cls V) (w : World) (y : R V) (x : V) (c : T) (s : S) (K : T → S → Prop) : Prop := IsQuad x s y fun n _ _ v => Told "self.docdata" [v, n, a.mod] w s y fun t s => K (c ++ t) s
theorem descStep_iff {a w y x c s} {K : T → S → Prop} {k : T → S → R V} (h : ∀ a s, K a s ↔ y = k a s) : DescStep a w y x c s K ↔ y = Then (descStep a x c w s) k := by
  unfold descStep; simp only [bind_run, then_then, pure_run, then_ok]; exact quad_iff fun _ _ _ _ => told_iff_ fun _ _ => h _ _
/-- :983-1000 -/
def dataAttr (o md : V) (a : Cls V) (x : V) (c : T) : M T := do
  let (n, _, _, v) ← quad x
  let base ← told "self.docother" [← call "getattr" [o, n], n, a.mod]
  if (← isA "getdoc" [v]) = true then
    let d ← told "self.markup" [← call "getdoc" [v], .meth (cs "self.preformat"), a.funcs, a.classes, md]
    return c ++ (cs "<dl><dt>" ++ (base ++ (cs "<dd><span class=\"code\">" ++ (d ++ cs "</span></dl>\n\n"))))
  else return c ++ (cs "<dl><dt>" ++ (base ++ cs "</dl>\n\n"))
def DataAttr (o md : V) (a : Cls V) (w : World) (y : R V) (x : V) (c : T) (s : S) (K : T → S → Prop) : Prop := IsQuad x s y fun n _ _ v => On (w.ask "getattr" [o, n] s) y fun z s => Told "self.docother" [z, n, a.mod] w s y fun base s =>
  IsA "getdoc" [v] w s y (fun s => On (w.ask "getdoc" [v] s) y fun d s => Told "self.markup" [d, .meth (cs "self.preformat"), a.funcs, a.classes, md] w s y fun d s => K (c ++ (cs "<dl><dt>" ++ (base ++ (cs "<dd><span class=\"code\">" ++ (d ++ cs "</span></dl>\n\n"))))) s)
    fun s => K (c ++ (cs "<dl><dt>" ++ (base ++ cs "</dl>\n\n"))) s
theorem dataAttr_iff {o m a w y x c s} {K : T → S → Prop} {k : T → S → R V} (h : ∀ a s, K a s ↔ y = k a s) : DataAttr o m a w y x c s K ↔ y = Then (dataAttr o m a x c w s) k := by
  unfold dataAttr; simp only [bind_run, ask_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact quad_iff fun _ _ _ _ => on_iff fun _ _ => told_iff_ fun _ _ => isA_iff (fun _ => by rw [if_pos rfl]; exact on_iff fun _ _ => told_iff_ fun _ _ => h _ _) fun _ => by rw [if_neg (by decide)]; exact h _ _
def linkIn (o c : V) : M T := do told "self.classlink" [c, ← readP o "__module__"]
def LinkIn (o c : V) (w : World) (s : S) (y : R V) (K : T → S → Prop) : Prop := ReadP o "__module__" w s y fun m s => Told "self.classlink" [c, m] w s y K
theorem linkIn_iff {o c w s y} {K : T → S → Prop} {k : T → S → R V} (h : ∀ a s, K a s ↔ y = k a s) : LinkIn o c w s y K ↔ y = Then (linkIn o c w s) k := by
  unfold linkIn; simp only [bind_run, then_then]; exact readP_iff fun _ _ => told_iff_ h
def tagOf (o c : V) : M T := if c = o then return cs "defined here:<br>\n" else do let l ← linkIn o c; return cs "inherited from " ++ (l ++ cs ":<br>\n")
def TagOf (o c : V) (w : World) (s : S) (y : R V) (K : T → S → Prop) : Prop := (c = o → K (cs "defined here:<br>\n") s) ∧ (¬c = o → LinkIn o c w s y fun l s => K (cs "inherited from " ++ (l ++ cs ":<br>\n")) s)
theorem tagOf_iff {o c w s y} {K : T → S → Prop} {k : T → S → R V} (h : ∀ a s, K a s ↔ y = k a s) : TagOf o c w s y K ↔ y = Then (tagOf o c w s) k := by
  unfold tagOf TagOf; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]; exact if_iff (h _ _) (linkIn_iff fun _ _ => h _ _)
def kinds : List String := ["method", "class method", "static method", "readonly property", "data descriptor", "data"]
def assertX : X := builtinX "AssertionError" [] []
/-- One round of `while attrs:` -/
def roundStep (o md : V) (a : Cls V) (r : V × List V) (c : Page) : M Page := do
  if o ≠ .meth (cs "object") ∧ r.1 = .meth (cs "object") then return c else
    let tag ← tagOf o r.1
    let (_, l) ← pair (← sortAttrs (V.list r.2) o)
    let l ← listM l
    let c ← group (spillStep o md a) (cs "Methods " ++ tag) "method" l c
    let c ← group (spillStep o md a) (cs "Class methods " ++ tag) "class method" l c
    let c ← group (spillStep o md a) (cs "Static methods " ++ tag) "static method" l c
    let c ← group (descStep a) (cs "Readonly properties " ++ tag) "readonly property" l c
    let c ← group (descStep a) (cs "Data descriptors " ++ tag) "data descriptor" l c
    let c ← group (dataAttr o md a) (cs "Data and other attributes " ++ tag) "data" l c
    if (l.all fun x => kinds.any fun k => kindIs k x) = true then return c else raise assertX
/-- The attributes of `object` are not shown but for `object` itself. The attributes of a class are sorted, and shown by their kind; one of another kind is an AssertionError behind all calls. -/
def RoundStep (o md : V) (a : Cls V) (w : World) (y : R V) (r : V × List V) (c : Page) (s : S) (K : Page → S → Prop) : Prop :=
  (o ≠ .meth (cs "object") ∧ r.1 = .meth (cs "object") → K c s) ∧ (¬(o ≠ .meth (cs "object") ∧ r.1 = .meth (cs "object")) → TagOf o r.1 w s y fun tag s => Step (SortAttrsAt (V.list r.2) o w s) y fun q s => IsPair q s y fun _ l => IsList l s y fun l =>
    Group (SpillStep o md a w y) (cs "Methods " ++ tag) "method" l c s fun c s => Group (SpillStep o md a w y) (cs "Class methods " ++ tag) "class method" l c s fun c s => Group (SpillStep o md a w y) (cs "Static methods " ++ tag) "static method" l c s fun c s =>
    Group (DescStep a w y) (cs "Readonly properties " ++ tag) "readonly property" l c s fun c s => Group (DescStep a w y) (cs "Data descriptors " ++ tag) "data descriptor" l c s fun c s => Group (DataAttr o md a w y) (cs "Data and other attributes " ++ tag) "data" l c s fun c s =>
    ((∀ x ∈ l, ∃ k ∈ ["method", "class method", "static method", "readonly property", "data descriptor", "data"], ∃ n h v, x.members = some [n, .str (cs k), h, v]) → K c s) ∧
    ((¬∀ x ∈ l, ∃ k ∈ ["method", "class method", "static method", "readonly property", "data descriptor", "data"], ∃ n h v, x.members = some [n, .str (cs k), h, v]) → y = (.error (builtinX "AssertionError" [] []), s)))
theorem kindIs_iff {k x} : kindIs k x = true ↔ ∃ n h v, x.members = some [n, .str (cs k), h, v] := by
  unfold kindIs
  constructor
  · intro h; split at h
    · rename_i n t c v e; have := of_decide_eq_true h; subst this; exact ⟨n, c, v, e⟩
    · cases h
  · rintro ⟨n, h, v, e⟩; rw [e]; simp
theorem roundStep_iff {o m a w y r c s} {K : Page → S → Prop} {k : Page → S → R V} (h : ∀ a s, K a s ↔ y = k a s) : RoundStep o m a w y r c s K ↔ y = Then (roundStep o m a r c w s) k := by
  have e : ∀ l : List V, (∀ x ∈ l, ∃ k ∈ ["method", "class method", "static method", "readonly property", "data descriptor", "data"], ∃ n h v, x.members = some [n, .str (cs k), h, v]) ↔ (l.all fun x => kinds.any fun k => kindIs k x) = true := fun l => by
    simp only [List.all_eq_true, List.any_eq_true, kindIs_iff]; exact Iff.rfl
  unfold roundStep RoundStep; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok, e]
  refine if_iff (h _ _) (tagOf_iff fun _ _ => step_iff (fun _ => sortAttrs_iff) fun _ _ => isPair_iff fun _ _ => isList_iff fun _ => ?_)
  refine group_iff (fun _ _ _ _ _ h => spillStep_iff h) fun _ _ => group_iff (fun _ _ _ _ _ h => spillStep_iff h) fun _ _ => group_iff (fun _ _ _ _ _ h => spillStep_iff h) fun _ _ => ?_
  exact group_iff (fun _ _ _ _ _ h => descStep_iff h) fun _ _ => group_iff (fun _ _ _ _ _ h => descStep_iff h) fun _ _ => group_iff (fun _ _ _ _ _ h => dataAttr_iff h) fun _ _ => if_iff (h _ _) Iff.rfl

/-! ### The page (:910-940, 1041-1065) -/
def mroPart (o : V) (mro : List V) : M Page := if 2 < mro.length then do
    let t ← fold (fun b c => do let l ← linkIn o b; return c ++ (cs "<dd>" ++ (l ++ cs "</dd>\n"))) mro (cs "<dl><dt>Method resolution order:</dt>\n")
    return (t ++ cs "</dl>\n", true)
  else return ([], false)
/-- The order of the classes is shown when there is more than the class and object. -/
def MroPart (o : V) (mro : List V) (w : World) (s : S) (y : R V) (K : Page → S → Prop) : Prop := (2 < mro.length → Fold (fun b c s K => LinkIn o b w s y fun l s => K (c ++ (cs "<dd>" ++ (l ++ cs "</dd>\n"))) s) (fun t s => K (t ++ cs "</dl>\n", true) s) mro (cs "<dl><dt>Method resolution order:</dt>\n") s) ∧
  (¬2 < mro.length → K ([], false) s)
theorem mroPart_iff {o m w s y} {K : Page → S → Prop} {k : Page → S → R V} (h : ∀ a s, K a s ↔ y = k a s) : MroPart o m w s y K ↔ y = Then (mroPart o m w s) k := by
  unfold mroPart MroPart; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  refine if_iff (fold_iff (P := fun b c s K => LinkIn o b w s y fun l s => K (c ++ (cs "<dd>" ++ (l ++ cs "</dd>\n"))) s) (f := fun b c => do let l ← linkIn o b; return c ++ (cs "<dd>" ++ (l ++ cs "</dd>\n"))) (fun _ _ _ _ _ h => ?_) (fun _ _ => h _ _) _ _ _) (h _ _)
  simp only [bind_run, then_then, pure_run, then_ok]; exact linkIn_iff fun _ _ => h _ _
def basesPart (o : V) (bases : List V) : M T := if bases = [] then return [] else do
  let l ← fold (fun b a => do let l ← linkIn o b; return a ++ [l]) bases []
  return cs "(" ++ (joinS (cs ", ") l ++ cs ")")
def BasesPart (o : V) (bases : List V) (w : World) (s : S) (y : R V) (K : T → S → Prop) : Prop := (bases = [] → K [] s) ∧ (¬bases = [] → Fold (fun b (a : List T) s K => LinkIn o b w s y fun l s => K (a ++ [l]) s) (fun l s => K (cs "(" ++ (joinS (cs ", ") l ++ cs ")")) s) bases [] s)
theorem basesPart_iff {o b w s y} {K : T → S → Prop} {k : T → S → R V} (h : ∀ a s, K a s ↔ y = k a s) : BasesPart o b w s y K ↔ y = Then (basesPart o b w s) k := by
  unfold basesPart BasesPart; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  refine if_iff (h _ _) (fold_iff (P := fun b (a : List T) s K => LinkIn o b w s y fun l s => K (a ++ [l]) s) (f := fun b a => do let l ← linkIn o b; return a ++ [l]) (fun _ _ _ _ _ h => ?_) (fun _ _ => h _ _) _ _ _)
  simp only [bind_run, then_then, pure_run, then_ok]; exact linkIn_iff fun _ _ => h _ _
/-- :1055-1062: the arguments of the class stand above its documentation. -/
def declDoc (o : V) (name : T) : M V := do
  let a ← call "_getargspec" [o]
  if a.truth = true ∧ a ≠ st "()" then
    let e ← told "self.escape" [a]
    let d ← call "getdoc" [o]
    let t ← (if d.truth = true then text d else return [])
    return .str (name ++ (e ++ (cs "\n\n" ++ t)))
  else call "getdoc" [o]
def DeclDoc (o : V) (name : T) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_getargspec" [o] s) y fun a s =>
  (a.truth = true ∧ a ≠ .str (cs "()") → Told "self.escape" [a] w s y fun e s => On (w.ask "getdoc" [o] s) y fun d s => (d.truth = true → IsText d s y fun t => y = (.ok (.str (name ++ (e ++ (cs "\n\n" ++ t)))), s)) ∧ (¬d.truth = true → y = (.ok (.str (name ++ (e ++ (cs "\n\n" ++ [])))), s))) ∧
  (¬(a.truth = true ∧ a ≠ .str (cs "()")) → y = w.ask "getdoc" [o] s)
theorem declDoc_iff {o n w s y} : DeclDoc o n w s y ↔ y = declDoc o n w s := by
  unfold declDoc; simp only [bind_run, ask_run, ite_run, then_ite, pure_run, then_ok]
  exact on_iff fun _ _ => if_iff (told_iff_ fun _ _ => on_iff fun _ _ => if_iff (isText_iff fun _ => Iff.rfl) Iff.rfl) Iff.rfl
def classTitle (name realname : T) : T := if name = realname then cs "<a name=\"" ++ (name ++ (cs "\">class <strong>" ++ (realname ++ cs "</strong></a>")))
  else cs "<strong>" ++ (name ++ (cs "</strong> = <a name=\"" ++ (name ++ (cs "\">class " ++ (realname ++ cs "</a>")))))
def ClassTitle (name realname r : T) : Prop := (name = realname → r = cs "<a name=\"" ++ (name ++ (cs "\">class <strong>" ++ (realname ++ cs "</strong></a>")))) ∧
  (¬name = realname → r = cs "<strong>" ++ (name ++ (cs "</strong> = <a name=\"" ++ (name ++ (cs "\">class " ++ (realname ++ cs "</a>"))))))
theorem classTitle_iff {n m r} : ClassTitle n m r ↔ r = classTitle n m := by unfold ClassTitle classTitle; by_cases h : n = m <;> simp [h]
def classEnd (o : V) (a : Cls V) (realname name : T) (bases : List V) (md : D) (c : Page) : M V := do
  let b ← basesPart o bases
  let d ← told "self.markup" [← declDoc o name, .meth (cs "self.preformat"), a.funcs, a.classes, md.val]
  call "self.section" [.str (classTitle name realname ++ b), st "title", .str c.1, .int 3, .str (around "<span class=\"code\">" d "<br>&nbsp;</span>")]
def docClass (o : V) (a : Cls V) : M V := do
  let realname ← text (← readP o "__name__")
  let name ← orName a.name realname
  let bases ← listM (← readP o "__bases__")
  let mro ← listM (← call "inspect.getmro" [o])
  let c ← mroPart o mro
  let l ← fold (shownStep o) (← listM (← call "classify_class_attrs" [o])) []
  let md ← fold (anchorStep o name) l []
  let c ← fold (roundStep o md.val a) (rounds (mro.length + l.length) mro l) c
  classEnd o a realname name bases md c
/-- All further arguments are not looked at. -/
def docClassA (o : V) (a : Cls (Option V)) (_ignored : List V) : M V := docClass o a.fill
def ClassEnd (o : V) (a : Cls V) (realname name : T) (bases : List V) (md : D) (c : Page) (w : World) (s : S) (y : R V) : Prop := BasesPart o bases w s y fun b s => Step (DeclDoc o name w s) y fun d s =>
  Told "self.markup" [d, .meth (cs "self.preformat"), a.funcs, a.classes, md.val] w s y fun d s => ∀ t, ClassTitle name realname t → ∀ u, Around "<span class=\"code\">" d "<br>&nbsp;</span>" u →
    y = w.ask "self.section" [.str (t ++ b), .str (cs "title"), .str c.1, .int 3, .str u] s
theorem classEnd_iff {o a r n b md c w s y} : ClassEnd o a r n b md c w s y ↔ y = classEnd o a r n b md c w s := by
  unfold classEnd ClassEnd; simp only [bind_run, the_iff fun _ => classTitle_iff, the_iff fun _ => around_iff]
  exact basesPart_iff fun _ _ => step_iff (fun _ => declDoc_iff) fun _ _ => told_iff_ fun _ _ => Iff.rfl
/-- The mro, the attributes that are shown, their anchors, the classes with their attributes, and at the end the section with the title and the documentation -/
def DocClassAt (o : V) (a : Cls V) (w : World) (s : S) (y : R V) : Prop := ReadP o "__name__" w s y fun r s => IsText r s y fun realname => OrName a.name realname s y fun name => ReadP o "__bases__" w s y fun b s => IsList b s y fun bases =>
  On (w.ask "inspect.getmro" [o] s) y fun m s => IsList m s y fun mro => MroPart o mro w s y fun c s => On (w.ask "classify_class_attrs" [o] s) y fun l s => IsList l s y fun l => Fold (ShownStep o w y) (fun l s =>
    Fold (AnchorStep o name w y) (fun md s => ∀ r, Rounds mro l r → Fold (RoundStep o md.val a w y) (fun c s => ClassEnd o a realname name bases md c w s y) r c s) l [] s) l [] s
theorem docClass_iff {o a w s y} : DocClassAt o a w s y ↔ y = docClass o a w s := by
  unfold docClass DocClassAt; simp only [bind_run, ask_run, the_iff fun r => rounds_iff _ _ _ r (Nat.le_refl _)]
  exact readP_iff fun _ _ => isText_iff fun _ => orName_iff fun _ => readP_iff fun _ _ => isList_iff fun _ => on_iff fun _ _ => isList_iff fun _ => mroPart_iff fun _ _ => on_iff fun _ _ => isList_iff fun _ =>
    fold_iff (P := ShownStep o w y) (f := shownStep o) (fun _ _ _ _ _ h => shownStep_iff h) (fun _ _ => fold_iff (P := AnchorStep o _ w y) (f := anchorStep o _) (fun _ _ _ _ _ h => anchorStep_iff h) (fun _ _ =>
      fold_iff (P := RoundStep o _ a w y) (f := roundStep o _ a) (fun _ _ _ _ _ h => roundStep_iff h) (fun _ _ => classEnd_iff) _ _ _) _ _ _) _ _ _
end PyLean.TextLibs.Pdb.Out.Dt.Pd
