import PyLean.TextLibs.Sx.Xml

/-! Lib/xml/sax/expatreader.py and Lib/xml/sax/__init__.py, in the frame of Pdb/Out.lean

The parser of pyexpat is an object of the outside: each method, each attribute that is read (`.x`) and each that is set (`setattr`) is a call, which may raise and may change the ExpatParser. A bound method of self that is given to it is the value `self.x`. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv

/-! ### What the functions share -/
def ex (n : String) : M V := ownA ("self." ++ n) "ExpatParser"
def Ex {β : Type} (s : S) (n : String) (y : R β) (K : V → Prop) : Prop := Own s ("self." ++ n) "ExpatParser" y K
theorem ex_iff {β : Type} {n : String} {w : World} {s : S} {y : R β} {K : V → Prop} {k : V → S → R β} (h : ∀ v, K v ↔ y = k v s) : Ex s n y K ↔ y = Then (ex n w s) k := own_iff h
def TryAt (P : R V → Prop) (c : List String) (H : X → S → R V → Prop) (y : R V) : Prop := Tried P c y (fun e s => H e s y) fun a s => y = (.ok a, s)
theorem try_iff {P : R V → Prop} {c} {H : X → S → R V → Prop} {m : M V} {h : X → M V} {w s} {y : R V} (h0 : ∀ x, P x ↔ x = m w s) (h1 : ∀ e s z, H e s z ↔ z = h e w s) : TryAt P c H y ↔ y = tryX m c h w s := by
  rw [try_run]; exact tried_iff h0 (fun _ _ => h1 _ _ _) fun _ _ => Iff.rfl
/-- A _ClosedParser: the numbers of the column and the line that it keeps -/
def closedV (column line : V) : V := V.list [cls "_ClosedParser", column, line]
def closedOf (v : V) : Option (V × V) := match v with | .cons (.meth n) (.cons c (.cons l .nil)) => if n = cs "_ClosedParser" then some (c, l) else none | _ => none
/-- `.x` is the lookup of x. -/
def bare (n : String) : String := if n.startsWith "." then (n.drop 1).toString else n
/-- A method of the parser; a _ClosedParser has none. -/
def ofParser (n : String) (p : V) (l : List V) : M V := if (closedOf p).isSome = true then raise (attrX p (bare n)) else method n p l
def OfParser (n : String) (p : V) (l : List V) (w : World) (s : S) (y : R V) : Prop := ((closedOf p).isSome = true → y = (.error (attrX p (bare n)), s)) ∧ (¬(closedOf p).isSome = true → Method n p l [] w s y)
theorem ofParser_iff {n p l w s y} : OfParser n p l w s y ↔ y = ofParser n p l w s := by unfold ofParser; rw [ite_run]; exact if_iff Iff.rfl method_iff
/-- `p.ErrorColumnNumber` and `p.ErrorLineNumber` -/
def columnOf (p : V) : M V := onSome (closedOf p) (fun c => return c.1) (method ".ErrorColumnNumber" p [])
def lineOf (p : V) : M V := onSome (closedOf p) (fun c => return c.2) (method ".ErrorLineNumber" p [])
def ColumnOf (p : V) (w : World) (s : S) (y : R V) : Prop := (∀ c l, closedOf p = some (c, l) → y = (.ok c, s)) ∧ (closedOf p = none → Method ".ErrorColumnNumber" p [] [] w s y)
def LineOf (p : V) (w : World) (s : S) (y : R V) : Prop := (∀ c l, closedOf p = some (c, l) → y = (.ok l, s)) ∧ (closedOf p = none → Method ".ErrorLineNumber" p [] [] w s y)
theorem columnOf_iff {p w s y} : ColumnOf p w s y ↔ y = columnOf p w s :=
  Iff.trans (b := OnSome (closedOf p) (fun c : V × V => y = (.ok c.1, s)) (Method ".ErrorColumnNumber" p [] [] w s y)) ⟨fun q => ⟨fun a e => q.1 a.1 a.2 e, q.2⟩, fun q => ⟨fun c l e => q.1 (c, l) e, q.2⟩⟩ (onSome_iff (p := fun c : V × V => return c.1) (fun _ => Iff.rfl) method_iff)
theorem lineOf_iff {p w s y} : LineOf p w s y ↔ y = lineOf p w s :=
  Iff.trans (b := OnSome (closedOf p) (fun c : V × V => y = (.ok c.2, s)) (Method ".ErrorLineNumber" p [] [] w s y)) ⟨fun q => ⟨fun a e => q.1 a.1 a.2 e, q.2⟩, fun q => ⟨fun c l e => q.1 (c, l) e, q.2⟩⟩ (onSome_iff (p := fun c : V × V => return c.2) (fun _ => Iff.rfl) method_iff)
/-- `p.n = v` for the parser p -/
def noSetX (p : V) (n : String) : X := builtinX "AttributeError" [] (cs "'" ++ (kindOf p ++ (cs "' object has no attribute '" ++ (cs n ++ cs "' and no __dict__ for setting new attributes"))))
def setTo (p : V) (n : String) (v : V) : M V := if known p = true then raise (noSetX p n) else quiet (call "setattr" [p, st n, v])
def SetTo (p : V) (n : String) (v : V) (w : World) (s : S) (y : R V) : Prop := (known p = true → y = (.error (noSetX p n), s)) ∧ (¬known p = true → Quiet (· = w.ask "setattr" [p, st n, v] s) y)
theorem setTo_iff {p n v w s y} : SetTo p n v w s y ↔ y = setTo p n v w s := by unfold setTo; rw [ite_run]; exact if_iff Iff.rfl (quiet_iff fun _ => Iff.rfl)
/-- `self._parser.n = v` for each (n, v) of l; self._parser is read anew each time. -/
def sets : List (String × V) → M V
  | [] => return .none
  | (n, v) :: l => do let p ← ex "_parser"; let _ ← setTo p n v; sets l
def SetsAt (w : World) (y : R V) : List (String × V) → S → Prop
  | [], s => y = (.ok .none, s)
  | (n, v) :: l, s => Ex s "_parser" y fun p => Got (SetTo p n v w s) y fun _ s => SetsAt w y l s
theorem sets_iff {w y} : ∀ l s, SetsAt w y l s ↔ y = sets l w s
  | [], _ => Iff.rfl
  | (n, v) :: l, s => by unfold SetsAt sets; simp only [bind_run]; exact ex_iff fun _ => got_iff (fun _ => setTo_iff) fun _ _ => sets_iff l _
def me (n : String) : V := cls ("self." ++ n)
/-- The last member of l, with those before it -/
def lastly (l : List V) (k : List V → V → M V) (q : M V) : M V := onSome l.getLast? (fun c => k l.dropLast c) q
def Lastly (l : List V) (K : List V → V → Prop) (Q : Prop) : Prop := (∀ a c, l = a ++ [c] → K a c) ∧ (l = [] → Q)
theorem lastly_iff {l K Q k q} {w : World} {s : S} {y : R V} (h : ∀ a c, K a c ↔ y = k a c w s) (h' : Q ↔ y = q w s) : Lastly l K Q ↔ y = lastly l k q w s := by
  unfold lastly
  rcases List.eq_nil_or_concat l with rfl | ⟨a, c, rfl⟩
  · exact ⟨fun r => h'.1 (r.2 rfl), fun r => ⟨fun a c e => (by simp at e), fun _ => h'.2 r⟩⟩
  · rw [List.concat_eq_append, List.getLast?_concat, List.dropLast_concat]
    exact ⟨fun r => (h a c).1 (r.1 a c rfl), fun r => ⟨fun a' c' e => (by obtain ⟨h1, h2⟩ := List.append_inj' e rfl; cases h1; cases h2; exact (h a c).2 r), fun e => by simp at e⟩⟩

/-! ### ExpatLocator (:43-74) -/
def loc : M V := ownA "self._ref" "ExpatLocator"
def Loc (s : S) (y : R V) (K : V → Prop) : Prop := Own s "self._ref" "ExpatLocator" y K
def locInit (parser : V) : M V := do let r ← call "_mkproxy" [parser]; keep [("self._ref", r)]
def LocInitAt (parser : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_mkproxy" [parser] s) y fun r s => y = (.ok .none, told [("self._ref", r)] s)
theorem locInit_iff {p w s y} : LocInitAt p w s y ↔ y = locInit p w s := by unfold locInit; rw [bind_run]; exact on_iff fun _ _ => Iff.rfl
/-- `parser._parser` is asked twice. -/
def locPlace (d : V) (f : V → M V) : M V := do
  let r ← loc
  let p ← method "._parser" r []
  if p = .none then return d else do let p ← method "._parser" r []; f p
def LocPlace (d : V) (F : V → S → R V → Prop) (w : World) (s : S) (y : R V) : Prop := Loc s y fun r => Got (Method "._parser" r [] [] w s) y fun p s => (p = .none → y = (.ok d, s)) ∧ (¬p = .none → Got (Method "._parser" r [] [] w s) y fun p s => F p s y)
theorem locPlace_iff {d F f w s y} (h : ∀ p s, F p s y ↔ y = f p w s) : LocPlace d F w s y ↔ y = locPlace d f w s := by
  unfold locPlace; simp only [bind_run]; exact own_iff fun _ => got_iff (fun _ => method_iff) fun _ _ => by rw [ite_run]; exact if_iff Iff.rfl (by rw [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => h _ _)
def locColumn : M V := locPlace .none columnOf
def locLine : M V := locPlace (.int 1) lineOf
def LocColumnAt (w : World) (s : S) (y : R V) : Prop := LocPlace .none (fun p s y => ColumnOf p w s y) w s y
def LocLineAt (w : World) (s : S) (y : R V) : Prop := LocPlace (.int 1) (fun p s y => LineOf p w s y) w s y
theorem locColumn_iff {w s y} : LocColumnAt w s y ↔ y = locColumn w s := locPlace_iff fun _ _ => columnOf_iff
theorem locLine_iff {w s y} : LocLineAt w s y ↔ y = locLine w s := locPlace_iff fun _ _ => lineOf_iff
def locId (m : String) : M V := do let r ← loc; if r = .none then return .none else do let v ← method "._source" r []; method m v []
def LocIdAt (m : String) (w : World) (s : S) (y : R V) : Prop := Loc s y fun r => (r = .none → y = (.ok .none, s)) ∧ (¬r = .none → Got (Method "._source" r [] [] w s) y fun v s => Method m v [] [] w s y)
theorem locId_iff {m w s y} : LocIdAt m w s y ↔ y = locId m w s := by
  unfold locId; rw [bind_run]; exact own_iff fun _ => by rw [ite_run]; exact if_iff Iff.rfl (by rw [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => method_iff)

/-! ### ExpatParser: __init__, parse, prepareParser, setContentHandler (:82-120) -/
def expatInit (namespaces bufsize : V) : M V := do
  let _ ← incrInit bufsize
  let x ← call "xmlreader.InputSource"
  let _ ← keep [("self._source", x), ("self._parser", .none), ("self._namespaces", namespaces), ("self._lex_handler_prop", .none), ("self._parsing", .bool false)]
  let e ← fresh .nil
  keep [("self._entity_stack", e), ("self._external_ges", .int 0), ("self._interning", .none)]
def ExpatInitAt (namespaces bufsize : V) (w : World) (s : S) (y : R V) : Prop := Got (IncrInitAt bufsize w s) y fun _ s => On (w.ask "xmlreader.InputSource" [] s) y fun x s =>
  Fresh .nil (told [("self._source", x), ("self._parser", .none), ("self._namespaces", namespaces), ("self._lex_handler_prop", .none), ("self._parsing", .bool false)] s) y fun e s =>
  y = (.ok .none, told [("self._entity_stack", e), ("self._external_ges", .int 0), ("self._interning", .none)] s)
theorem expatInit_iff {n b w s y} : ExpatInitAt n b w s y ↔ y = expatInit n b w s := by
  unfold expatInit; simp only [bind_run, keep_run, then_ok]; exact got_iff (fun _ => incrInit_iff) fun _ _ => on_iff fun _ _ => fresh_iff fun _ _ => Iff.rfl
/-- parse: on every exception the source is closed, and the same exception goes on. -/
def expatParse (n : Nat) (source : V) : M V := do
  let source ← call "saxutils.prepare_input_source" [source]
  set "self._source" source
  tryX (do
    let _ ← call "self.reset"
    let h ← ex "_cont_handler"
    let f ← method ".setDocumentLocator" h []
    let l ← call "ExpatLocator" [cls "self"]
    let _ ← callK f [l] []
    incrParse "ExpatParser" n source) ["BaseException"] fun e => do let _ ← call "self._close_source"; raise e
def ExpatParseAt (n : Nat) (source : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "saxutils.prepare_input_source" [source] s) y fun src s =>
  TryAt (fun z => On (w.ask "self.reset" [] (told [("self._source", src)] s)) z fun _ s => Ex s "_cont_handler" z fun h => Got (Method ".setDocumentLocator" h [] [] w s) z fun f s => On (w.ask "ExpatLocator" [cls "self"] s) z fun l s => Got (CallK f [l] [] w s) z fun _ s =>
    IncrParseAt "ExpatParser" n src w s z) ["BaseException"] (fun e s z => On (w.ask "self._close_source" [] s) z fun _ s => z = (.error e, s)) y
theorem expatParse_iff {n v w s y} : ExpatParseAt n v w s y ↔ y = expatParse n v w s := by
  unfold expatParse; simp only [bind_run, set_run, then_ok]
  exact on_iff fun _ _ => try_iff (fun _ => by simp only [bind_run]; exact on_iff fun _ _ => ex_iff fun _ => got_iff (fun _ => method_iff) fun _ _ => on_iff fun _ _ => got_iff (fun _ => callK_iff) fun _ _ => incrParse_iff) fun _ _ _ => by rw [bind_run]; exact on_iff fun _ _ => Iff.rfl
theorem expatParse_settled (v : V) : Settled fun n => expatParse n v := fun n m h => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_try (by decide) (le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => incrParse_settled _ _ n m h) fun _ => le_refl _
/-- prepareParser: the source is asked for its id twice. -/
def prepParser (source : V) : M V := do
  let i ← method "getSystemId" source []
  if i = .none then return .none else do
    let p ← ex "_parser"
    let f ← ofParser ".SetBase" p []
    let i ← method "getSystemId" source []
    quiet (callK f [i] [])
def PrepParserAt (source : V) (w : World) (s : S) (y : R V) : Prop := Got (Method "getSystemId" source [] [] w s) y fun i s => (i = .none → y = (.ok .none, s)) ∧ (¬i = .none → Ex s "_parser" y fun p => Got (OfParser ".SetBase" p [] w s) y fun f s =>
  Got (Method "getSystemId" source [] [] w s) y fun i s => Quiet (CallK f [i] [] w s) y)
theorem prepParser_iff {v w s y} : PrepParserAt v w s y ↔ y = prepParser v w s := by
  unfold prepParser; rw [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => by
    rw [ite_run]; exact if_iff Iff.rfl (by simp only [bind_run]; exact ex_iff fun _ => got_iff (fun _ => ofParser_iff) fun _ _ => got_iff (fun _ => method_iff) fun _ _ => quiet_iff fun _ => callK_iff)
def setCont (h : V) : M V := do set "self._cont_handler" h; let p ← ex "_parsing"; ifV p (quiet (call "self._reset_cont_handler")) (return .none)
def SetContAt (h : V) (w : World) (s : S) (y : R V) : Prop := ∀ s1, s1 = told [("self._cont_handler", h)] s → Ex s1 "_parsing" y fun p => IfV p w s1 y (fun s => Quiet (· = w.ask "self._reset_cont_handler" [] s) y) fun s => y = (.ok .none, s)
theorem setCont_iff {h w s y} : SetContAt h w s y ↔ y = setCont h w s := by
  unfold setCont SetContAt; simp only [bind_run, set_run, then_ok, forall_eq]; exact ex_iff fun _ => ifV_iff (fun _ => quiet_iff fun _ => Iff.rfl) fun _ => Iff.rfl

/-! ### Features and properties (:122-194) -/
/-- `if name == t: a else: b` -/
def whenEq (name : V) (t : String) (a b : M V) : M V := do let e ← cmpM .eq name (st t); ifV e a b
def WhenEq (name : V) (t : String) (w : World) (s : S) (y : R V) (A B : S → Prop) : Prop := Got (CmpAt .eq name (st t) w s) y fun e s => IfV e w s y A B
theorem whenEq_iff {n t w s y} {A B : S → Prop} {a b : M V} (h1 : ∀ s, A s ↔ y = a w s) (h2 : ∀ s, B s ↔ y = b w s) : WhenEq n t w s y A B ↔ y = whenEq n t a b w s := by
  unfold whenEq; rw [bind_run]; exact got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff h1 h2
/-- `if name in (t, ...): a else: b`: the texts of the tuple stand on the left of ==. -/
def whenIn (name : V) (a b : M V) : List String → M V
  | [] => b
  | t :: l => do let e ← cmpM .eq (st t) name; ifV e a (whenIn name a b l)
def WhenIn (name : V) (w : World) (y : R V) (A B : S → Prop) : List String → S → Prop
  | [], s => B s
  | t :: l, s => Got (CmpAt .eq (st t) name w s) y fun e s => IfV e w s y A (WhenIn name w y A B l)
theorem whenIn_iff {n w y} {A B : S → Prop} {a b : M V} (h1 : ∀ s, A s ↔ y = a w s) (h2 : ∀ s, B s ↔ y = b w s) : ∀ l s, WhenIn n w y A B l s ↔ y = whenIn n a b l w s
  | [], s => h2 s
  | t :: l, s => by unfold WhenIn whenIn; rw [bind_run]; exact got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff h1 (whenIn_iff h1 h2 l)
def notSupported (t : String) : X := saxX "SAXNotSupportedException" (cs t)
def getFeature (name : V) : M V :=
  whenEq name "http://xml.org/sax/features/namespaces" (ex "_namespaces") <|
  whenEq name "http://xml.org/sax/features/string-interning" (do let i ← ex "_interning"; return .bool (decide (i ≠ .none))) <|
  whenIn name (return .int 0) (whenEq name "http://xml.org/sax/features/external-general-entities" (ex "_external_ges") (unknown "Feature" name))
    ["http://xml.org/sax/features/validation", "http://xml.org/sax/features/external-parameter-entities", "http://xml.org/sax/features/namespace-prefixes"]
def GetFeatureAt (name : V) (w : World) (s : S) (y : R V) : Prop :=
  WhenEq name "http://xml.org/sax/features/namespaces" w s y (fun s => Ex s "_namespaces" y fun v => y = (.ok v, s)) <|
  fun s => WhenEq name "http://xml.org/sax/features/string-interning" w s y (fun s => Ex s "_interning" y fun i => (i = .none → y = (.ok (.bool false), s)) ∧ (¬i = .none → y = (.ok (.bool true), s))) <|
  WhenIn name w y (fun s => y = (.ok (.int 0), s)) (fun s => WhenEq name "http://xml.org/sax/features/external-general-entities" w s y (fun s => Ex s "_external_ges" y fun v => y = (.ok v, s)) (UnknownAt "Feature" name w · y))
    ["http://xml.org/sax/features/validation", "http://xml.org/sax/features/external-parameter-entities", "http://xml.org/sax/features/namespace-prefixes"]
theorem exf_iff {n w s y} : (Ex s n y fun v => y = (.ok v, s)) ↔ y = ex n w s := field_iff
theorem getFeature_iff {n w s y} : GetFeatureAt n w s y ↔ y = getFeature n w s :=
  whenEq_iff (fun _ => exf_iff) fun _ => whenEq_iff (fun s => by
    rw [bind_run]; refine ex_iff fun i => ?_
    by_cases h : i = .none
    · subst h; exact ⟨fun q => q.1 rfl, fun q => ⟨fun _ => q, fun n => absurd rfl n⟩⟩
    · have e : decide (i ≠ .none) = true := decide_eq_true h
      rw [e]; exact ⟨fun q => q.2 h, fun q => ⟨fun n => absurd n h, fun _ => q⟩⟩) fun _ => whenIn_iff (w := w) (y := y) (A := fun s => y = (.ok (.int 0), s)) (a := return .int 0) (b := whenEq n "http://xml.org/sax/features/external-general-entities" (ex "_external_ges") (unknown "Feature" n)) (fun _ => Iff.rfl) (fun _ => whenEq_iff (fun _ => exf_iff) fun _ => unknown_iff) _ _
/-- `if state: raise SAXNotSupportedException(t)` -/
def refuse (state : V) (t : String) : M V := ifV state (raise (notSupported t)) (return .none)
def Refuse (state : V) (t : String) (w : World) (s : S) (y : R V) : Prop := IfV state w s y (fun s => y = (.error (notSupported t), s)) fun s => y = (.ok .none, s)
theorem refuse_iff {v t w s y} : Refuse v t w s y ↔ y = refuse v t w s := ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl
/-- A true state for the interning keeps the dict that is there, or makes a new one. -/
def interning (state : V) : M V := ifV state (do let i ← ex "_interning"; if i = .none then do let d ← fresh (dictV []); keep [("self._interning", d)] else return .none) (keep [("self._interning", .none)])
def Interning (state : V) (w : World) (s : S) (y : R V) : Prop := IfV state w s y (fun s => Ex s "_interning" y fun i => (i = .none → Fresh (dictV []) s y fun d s => y = (.ok .none, told [("self._interning", d)] s)) ∧ (¬i = .none → y = (.ok .none, s))) fun s => y = (.ok .none, told [("self._interning", .none)] s)
theorem interning_iff {v w s y} : Interning v w s y ↔ y = interning v w s := ifV_iff (fun _ => by rw [bind_run]; exact ex_iff fun _ => by rw [ite_run]; exact if_iff (by rw [bind_run]; exact fresh_iff fun _ _ => Iff.rfl) Iff.rfl) fun _ => Iff.rfl
def setFeature (name state : V) : M V := do
  let p ← ex "_parsing"
  ifV p (raise (notSupported "Cannot set features while parsing")) <|
  whenEq name "http://xml.org/sax/features/namespaces" (keep [("self._namespaces", state)]) <|
  whenEq name "http://xml.org/sax/features/external-general-entities" (keep [("self._external_ges", state)]) <|
  whenEq name "http://xml.org/sax/features/string-interning" (interning state) <|
  whenEq name "http://xml.org/sax/features/validation" (refuse state "expat does not support validation") <|
  whenEq name "http://xml.org/sax/features/external-parameter-entities" (refuse state "expat does not read external parameter entities") <|
  whenEq name "http://xml.org/sax/features/namespace-prefixes" (refuse state "expat does not report namespace prefixes") (unknown "Feature" name)
def SetFeatureAt (name state : V) (w : World) (s : S) (y : R V) : Prop := Ex s "_parsing" y fun p => IfV p w s y (fun s => y = (.error (notSupported "Cannot set features while parsing"), s)) <|
  fun s => WhenEq name "http://xml.org/sax/features/namespaces" w s y (fun s => y = (.ok .none, told [("self._namespaces", state)] s)) <|
  fun s => WhenEq name "http://xml.org/sax/features/external-general-entities" w s y (fun s => y = (.ok .none, told [("self._external_ges", state)] s)) <|
  fun s => WhenEq name "http://xml.org/sax/features/string-interning" w s y (Interning state w · y) <|
  fun s => WhenEq name "http://xml.org/sax/features/validation" w s y (Refuse state "expat does not support validation" w · y) <|
  fun s => WhenEq name "http://xml.org/sax/features/external-parameter-entities" w s y (Refuse state "expat does not read external parameter entities" w · y) <|
  fun s => WhenEq name "http://xml.org/sax/features/namespace-prefixes" w s y (Refuse state "expat does not report namespace prefixes" w · y) (UnknownAt "Feature" name w · y)
theorem setFeature_iff {n v w s y} : SetFeatureAt n v w s y ↔ y = setFeature n v w s := by
  unfold setFeature; rw [bind_run]
  exact ex_iff fun _ => ifV_iff (fun _ => Iff.rfl) fun _ => whenEq_iff (fun _ => Iff.rfl) fun _ => whenEq_iff (fun _ => Iff.rfl) fun _ => whenEq_iff (fun _ => interning_iff) fun _ => whenEq_iff (fun _ => refuse_iff) fun _ => whenEq_iff (fun _ => refuse_iff) fun _ => whenEq_iff (fun _ => refuse_iff) fun _ => unknown_iff
def noXmlString : X := saxX "SAXNotRecognizedException" (cs "This version of expat does not support getting the XML string")
/-- The text that expat has now; a _ClosedParser is true and has no GetInputContext. -/
def xmlString : M V := do
  let p ← ex "_parser"
  ifV p (do
    let p ← ex "_parser"
    if (closedOf p).isSome = true then raise noXmlString else hasM p "GetInputContext" (do let p ← ex "_parser"; ofParser "GetInputContext" p []) (raise noXmlString)) (raise (notSupported "XML string cannot be returned when not parsing"))
def XmlString (w : World) (s : S) (y : R V) : Prop := Ex s "_parser" y fun p => IfV p w s y (fun s => Ex s "_parser" y fun p => ((closedOf p).isSome = true → y = (.error noXmlString, s)) ∧ (¬(closedOf p).isSome = true →
  HasM p "GetInputContext" w s y (fun s => Ex s "_parser" y fun p => OfParser "GetInputContext" p [] w s y) fun s => y = (.error noXmlString, s))) fun s => y = (.error (notSupported "XML string cannot be returned when not parsing"), s)
theorem xmlString_iff {w s y} : XmlString w s y ↔ y = xmlString w s := by
  unfold xmlString; rw [bind_run]
  exact ex_iff fun _ => ifV_iff (fun _ => by rw [bind_run]; exact ex_iff fun _ => by rw [ite_run]; exact if_iff Iff.rfl (hasM_iff (fun _ => by rw [bind_run]; exact ex_iff fun _ => ofParser_iff) fun _ => Iff.rfl)) fun _ => Iff.rfl
def getProperty (name : V) : M V :=
  whenEq name "http://xml.org/sax/properties/lexical-handler" (ex "_lex_handler_prop") <| whenEq name "http://www.python.org/sax/properties/interning-dict" (ex "_interning") <|
  whenEq name "http://xml.org/sax/properties/xml-string" xmlString (unknown "Property" name)
def GetPropertyAt (name : V) (w : World) (s : S) (y : R V) : Prop :=
  WhenEq name "http://xml.org/sax/properties/lexical-handler" w s y (fun s => Ex s "_lex_handler_prop" y fun v => y = (.ok v, s)) <| fun s => WhenEq name "http://www.python.org/sax/properties/interning-dict" w s y (fun s => Ex s "_interning" y fun v => y = (.ok v, s)) <|
  fun s => WhenEq name "http://xml.org/sax/properties/xml-string" w s y (XmlString w · y) (UnknownAt "Property" name w · y)
theorem getProperty_iff {n w s y} : GetPropertyAt n w s y ↔ y = getProperty n w s := whenEq_iff (fun _ => exf_iff) fun _ => whenEq_iff (fun _ => exf_iff) fun _ => whenEq_iff (fun _ => xmlString_iff) fun _ => unknown_iff
def notSettable (t : T) : X := saxX "SAXNotSupportedException" (cs "Property '" ++ (t ++ cs "' cannot be set"))
def setProperty (name value : V) : M V :=
  whenEq name "http://xml.org/sax/properties/lexical-handler" (do set "self._lex_handler_prop" value; let p ← ex "_parsing"; ifV p (quiet (call "self._reset_lex_handler_prop")) (return .none)) <|
  whenEq name "http://www.python.org/sax/properties/interning-dict" (keep [("self._interning", value)]) <|
  whenEq name "http://xml.org/sax/properties/xml-string" (do let t ← Dt.pctM strN name; raise (notSettable t)) (unknown "Property" name)
def SetPropertyAt (name value : V) (w : World) (s : S) (y : R V) : Prop :=
  WhenEq name "http://xml.org/sax/properties/lexical-handler" w s y (fun s => ∀ s1, s1 = told [("self._lex_handler_prop", value)] s → Ex s1 "_parsing" y fun p => IfV p w s1 y (fun s => Quiet (· = w.ask "self._reset_lex_handler_prop" [] s) y) fun s => y = (.ok .none, s)) <|
  fun s => WhenEq name "http://www.python.org/sax/properties/interning-dict" w s y (fun s => y = (.ok .none, told [("self._interning", value)] s)) <|
  fun s => WhenEq name "http://xml.org/sax/properties/xml-string" w s y (fun s => Dt.PctAt (fun v K => StrN v w s y K) name s y fun t s => y = (.error (notSettable t), s)) (UnknownAt "Property" name w · y)
theorem setProperty_iff {n v w s y} : SetPropertyAt n v w s y ↔ y = setProperty n v w s :=
  whenEq_iff (fun _ => by simp only [bind_run, set_run, then_ok, forall_eq]; exact ex_iff fun _ => ifV_iff (fun _ => quiet_iff fun _ => Iff.rfl) fun _ => Iff.rfl) fun _ => whenEq_iff (fun _ => Iff.rfl) fun _ => whenEq_iff (fun s => by
    rw [bind_run]; exact Dt.pctM_iff (w := w) (f := strN) (F := fun v K => StrN v w s y K) (fun _ _ _ h => strN_iff h) fun _ _ => Iff.rfl) fun _ => unknown_iff

/-! ### feed, flush, _close_source, close (:198-259) -/
/-- What feed and flush do with an expat.error e: a SAXParseException of its text, of e and of the reader itself goes to fatalError, whose return ends it. -/
def report (e : X) : M V := do
  let c ← call ".code" [excObj e]
  let t ← call "expat.ErrorString" [c]
  let x ← call "SAXParseException" [t, excObj e, cls "self"]
  pass "ExpatParser" "_err_handler" "fatalError" [x]
def Report (e : X) (w : World) (s : S) (y : R V) : Prop := On (w.ask ".code" [excObj e] s) y fun c s => On (w.ask "expat.ErrorString" [c] s) y fun t s => On (w.ask "SAXParseException" [t, excObj e, cls "self"] s) y fun x s => PassAt "ExpatParser" "_err_handler" "fatalError" [x] w s y
theorem report_iff {e w s y} : Report e w s y ↔ y = report e w s := by unfold report; simp only [bind_run]; exact on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => pass_iff
def onParser (n : String) (l : List V) : M V := do let p ← ex "_parser"; quiet (ofParser n p l)
def OnParser (n : String) (l : List V) (w : World) (s : S) (y : R V) : Prop := Ex s "_parser" y fun p => Quiet (OfParser n p l w s) y
theorem onParser_iff {n l w s y} : OnParser n l w s y ↔ y = onParser n l w s := by unfold onParser; rw [bind_run]; exact ex_iff fun _ => quiet_iff fun _ => ofParser_iff
def feed (data isFinal : V) : M V := do
  let p ← ex "_parsing"
  let _ ← ifV p (return .none) (do let _ ← call "self.reset"; set "self._parsing" (.bool true); pass "ExpatParser" "_cont_handler" "startDocument" [])
  tryX (onParser "Parse" [data, isFinal]) ["ExpatError"] report
def FeedAt (data isFinal : V) (w : World) (s : S) (y : R V) : Prop := Ex s "_parsing" y fun p =>
  Got (fun z => IfV p w s z (fun s => z = (.ok .none, s)) fun s => On (w.ask "self.reset" [] s) z fun _ s => PassAt "ExpatParser" "_cont_handler" "startDocument" [] w (told [("self._parsing", .bool true)] s) z) y fun _ s =>
  TryAt (OnParser "Parse" [data, isFinal] w s) ["ExpatError"] (fun e s z => Report e w s z) y
theorem feed_iff {d f w s y} : FeedAt d f w s y ↔ y = feed d f w s := by
  unfold feed; simp only [bind_run]
  exact ex_iff fun _ => got_iff (fun _ => ifV_iff (fun _ => Iff.rfl) fun _ => by simp only [bind_run, set_run, then_ok]; exact on_iff fun _ _ => pass_iff) fun _ _ => try_iff (fun _ => onParser_iff) fun _ _ _ => report_iff
def flush : M V := do
  let p ← ex "_parser"
  if p = .none then return .none else do
    let was ← ofParser "GetReparseDeferralEnabled" p []
    endsM (tryX (do let _ ← onParser "SetReparseDeferralEnabled" [.bool false]; onParser "Parse" [bytesV [], .bool false]) ["ExpatError"] report) (onParser "SetReparseDeferralEnabled" [was])
def FlushAt (w : World) (s : S) (y : R V) : Prop := Ex s "_parser" y fun p => (p = .none → y = (.ok .none, s)) ∧ (¬p = .none → Got (OfParser "GetReparseDeferralEnabled" p [] w s) y fun was s =>
  Ends (TryAt (fun z => Got (OnParser "SetReparseDeferralEnabled" [.bool false] w s) z fun _ s => OnParser "Parse" [bytesV [], .bool false] w s z) ["ExpatError"] fun e s z => Report e w s z) (fun s z => OnParser "SetReparseDeferralEnabled" [was] w s z) y)
theorem flush_iff {w s y} : FlushAt w s y ↔ y = flush w s := by
  unfold flush; rw [bind_run]; exact ex_iff fun _ => by
    rw [ite_run]; exact if_iff Iff.rfl (by rw [bind_run]; exact got_iff (fun _ => ofParser_iff) fun _ _ => ends_iff (fun _ => try_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => onParser_iff) fun _ _ => onParser_iff) fun _ _ _ => report_iff) fun _ _ => onParser_iff)
/-- `file = source.m(); if file is not None: file.close()` -/
def shut (source : V) (m : String) : M V := do let f ← method m source []; if f = .none then return .none else quiet (method "close" f [])
def Shut (source : V) (m : String) (w : World) (s : S) (y : R V) : Prop := Got (Method m source [] [] w s) y fun f s => (f = .none → y = (.ok .none, s)) ∧ (¬f = .none → Quiet (Method "close" f [] [] w s) y)
theorem shut_iff {v m w s y} : Shut v m w s y ↔ y = shut v m w s := by unfold shut; rw [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => by rw [ite_run]; exact if_iff Iff.rfl (quiet_iff fun _ => method_iff)
def closeSource : M V := do let v ← ex "_source"; endsM (shut v "getCharacterStream") (shut v "getByteStream")
def CloseSourceAt (w : World) (s : S) (y : R V) : Prop := Ex s "_source" y fun v => Ends (Shut v "getCharacterStream" w s) (fun s z => Shut v "getByteStream" w s z) y
theorem closeSource_iff {w s y} : CloseSourceAt w s y ↔ y = closeSource w s := by unfold closeSource; rw [bind_run]; exact ex_iff fun _ => ends_iff (fun _ => shut_iff) fun _ _ => shut_iff
/-- `isinstance(p, _ClosedParser)` -/
def ifClosed (p : V) (a b : M V) : M V := if (closedOf p).isSome = true then a else isA false p (cls "_ClosedParser") a b
def IfClosed (p : V) (w : World) (s : S) (y : R V) (A B : S → Prop) : Prop := ((closedOf p).isSome = true → A s) ∧ (¬(closedOf p).isSome = true → IsA false p (cls "_ClosedParser") w s y A B)
theorem ifClosed_iff {p w s y} {A B : S → Prop} {a b : M V} (h1 : ∀ s, A s ↔ y = a w s) (h2 : ∀ s, B s ↔ y = b w s) : IfClosed p w s y A B ↔ y = ifClosed p a b w s := by unfold ifClosed; rw [ite_run]; exact if_iff (h1 _) (isA_iff h1 h2)
/-- What close does in the end, after an exception too: the two numbers of a parser that is still there are kept in a _ClosedParser, and the source is closed. -/
def closing : M V := do
  set "self._parsing" (.bool false)
  let p ← ex "_parser"
  let _ ← (if p = .none then return .none else do
    let c ← columnOf p
    let p ← ex "_parser"
    let l ← lineOf p
    keep [("self._parser", closedV c l)] : M V)
  call "self._close_source"
def Closing (w : World) (s : S) (y : R V) : Prop := ∀ s1, s1 = told [("self._parsing", .bool false)] s → Ex s1 "_parser" y fun p => Got (fun z => (p = V.none → z = (.ok V.none, s1)) ∧ (¬p = V.none →
  Got (ColumnOf p w s1) z fun c s => Ex s "_parser" z fun p => Got (LineOf p w s) z fun l s => z = (.ok V.none, told [("self._parser", closedV c l)] s))) y fun _ s => y = w.ask "self._close_source" [] s
theorem closing_iff {w s y} : Closing w s y ↔ y = closing w s := by
  unfold closing Closing; simp only [bind_run, set_run, then_ok, forall_eq]
  exact ex_iff fun _ => got_iff (fun _ => by rw [ite_run]; exact if_iff Iff.rfl (by simp only [bind_run]; exact got_iff (fun _ => columnOf_iff) fun _ _ => ex_iff fun _ => got_iff (fun _ => lineOf_iff) fun _ _ => Iff.rfl)) fun _ _ => Iff.rfl
def close : M V := do
  let e ← ex "_entity_stack"
  let l ← heldAs listOf e
  if l ≠ [] then return .none else do
    let p ← ex "_parser"
    if p = .none then return .none else ifClosed p (return .none) (endsM (do
      let _ ← call "self.feed" [bytesV []] [(cs "isFinal", .bool true)]
      let _ ← pass "ExpatParser" "_cont_handler" "endDocument" []
      keep [("self._parsing", .bool false), ("self._parser", .none)]) closing)
def CloseAt (w : World) (s : S) (y : R V) : Prop := Ex s "_entity_stack" y fun e => HeldAs listOf e s y fun l => (l ≠ [] → y = (.ok .none, s)) ∧ (¬l ≠ [] → Ex s "_parser" y fun p => (p = .none → y = (.ok .none, s)) ∧ (¬p = .none →
  IfClosed p w s y (fun s => y = (.ok .none, s)) fun s => Ends (fun z => On (w.ask "self.feed" [bytesV []] s [(cs "isFinal", .bool true)]) z fun _ s => Got (PassAt "ExpatParser" "_cont_handler" "endDocument" [] w s) z fun _ s =>
    z = (.ok .none, told [("self._parsing", .bool false), ("self._parser", .none)] s)) (fun s z => Closing w s z) y))
theorem close_iff {w s y} : CloseAt w s y ↔ y = close w s := by
  unfold close; simp only [bind_run]
  exact ex_iff fun _ => heldAs_iff fun _ => by
    rw [ite_run]; exact if_iff Iff.rfl (by
      rw [bind_run]; exact ex_iff fun _ => by
        rw [ite_run]; exact if_iff Iff.rfl (ifClosed_iff (fun _ => Iff.rfl) fun _ => ends_iff (fun _ => by simp only [bind_run]; exact on_iff fun _ _ => got_iff (fun _ => pass_iff) fun _ _ => Iff.rfl) fun _ _ => closing_iff))

/-! ### _reset_cont_handler, _reset_lex_handler_prop, reset (:261-317), the place (:321-335) -/
/-- `self._parser.n = self._cont_handler.m`: the method is looked up first. -/
def linkCont (n m : String) : M V := do let v ← give "ExpatParser" "_cont_handler" m []; sets [(n, v)]
def LinkCont (n m : String) (w : World) (s : S) (y : R V) : Prop := Got (GiveAt "ExpatParser" "_cont_handler" m [] w s) y fun v s => SetsAt w y [(n, v)] s
theorem linkCont_iff {n m w s y} : LinkCont n m w s y ↔ y = linkCont n m w s := by unfold linkCont; rw [bind_run]; exact got_iff (fun _ => give_iff) fun _ _ => sets_iff _ _
def resetCont : M V := do let _ ← linkCont "ProcessingInstructionHandler" ".processingInstruction"; linkCont "CharacterDataHandler" ".characters"
def ResetContAt (w : World) (s : S) (y : R V) : Prop := Got (LinkCont "ProcessingInstructionHandler" ".processingInstruction" w s) y fun _ s => LinkCont "CharacterDataHandler" ".characters" w s y
theorem resetCont_iff {w s y} : ResetContAt w s y ↔ y = resetCont w s := by unfold resetCont; rw [bind_run]; exact got_iff (fun _ => linkCont_iff) fun _ _ => linkCont_iff
/-- `parser.n = lex.m` for each (n, m) of l, or a value of its own -/
def links (lex parser : V) : List (String × Sum String V) → M V
  | [] => return .none
  | (n, .inl m) :: l => do let v ← method m lex []; let _ ← setTo parser n v; links lex parser l
  | (n, .inr v) :: l => do let _ ← setTo parser n v; links lex parser l
def Links (lex parser : V) (w : World) (y : R V) : List (String × Sum String V) → S → Prop
  | [], s => y = (.ok .none, s)
  | (n, .inl m) :: l, s => Got (Method m lex [] [] w s) y fun v s => Got (SetTo parser n v w s) y fun _ s => Links lex parser w y l s
  | (n, .inr v) :: l, s => Got (SetTo parser n v w s) y fun _ s => Links lex parser w y l s
theorem links_iff {x p w y} : ∀ l s, Links x p w y l s ↔ y = links x p l w s
  | [], _ => Iff.rfl
  | (n, .inl m) :: l, s => by unfold Links links; simp only [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => setTo_iff) fun _ _ => links_iff l _
  | (n, .inr v) :: l, s => by unfold Links links; simp only [bind_run]; exact got_iff (fun _ => setTo_iff) fun _ _ => links_iff l _
/-- The five handlers of the lexical handler, or None for each; start_doctype_decl is the one of the reader, which changes the order of the arguments. -/
def resetLex : M V := do
  let lex ← ex "_lex_handler_prop"
  let p ← ex "_parser"
  if lex = .none then links lex p [("CommentHandler", .inr .none), ("StartCdataSectionHandler", .inr .none), ("EndCdataSectionHandler", .inr .none), ("StartDoctypeDeclHandler", .inr .none), ("EndDoctypeDeclHandler", .inr .none)]
  else links lex p [("CommentHandler", .inl ".comment"), ("StartCdataSectionHandler", .inl ".startCDATA"), ("EndCdataSectionHandler", .inl ".endCDATA"), ("StartDoctypeDeclHandler", .inr (me "start_doctype_decl")), ("EndDoctypeDeclHandler", .inl ".endDTD")]
def ResetLexAt (w : World) (s : S) (y : R V) : Prop := Ex s "_lex_handler_prop" y fun lex => Ex s "_parser" y fun p =>
  (lex = .none → Links lex p w y [("CommentHandler", .inr .none), ("StartCdataSectionHandler", .inr .none), ("EndCdataSectionHandler", .inr .none), ("StartDoctypeDeclHandler", .inr .none), ("EndDoctypeDeclHandler", .inr .none)] s) ∧
  (¬lex = .none → Links lex p w y [("CommentHandler", .inl ".comment"), ("StartCdataSectionHandler", .inl ".startCDATA"), ("EndCdataSectionHandler", .inl ".endCDATA"), ("StartDoctypeDeclHandler", .inr (cls "self.start_doctype_decl")), ("EndDoctypeDeclHandler", .inl ".endDTD")] s)
theorem resetLex_iff {w s y} : ResetLexAt w s y ↔ y = resetLex w s := by unfold resetLex; simp only [bind_run]; exact ex_iff fun _ => ex_iff fun _ => by rw [ite_run]; exact if_iff (links_iff _ _) (links_iff _ _)
/-- `self._parser = expat.ParserCreate(self._source.getEncoding(), *l, intern=self._interning)` -/
def create (l : List V) : M V := do
  let e ← give "ExpatParser" "_source" "getEncoding" []
  let i ← ex "_interning"
  let p ← call "expat.ParserCreate" (e :: l) [(cs "intern", i)]
  keep [("self._parser", p)]
def Create (l : List V) (w : World) (s : S) (y : R V) : Prop := Got (GiveAt "ExpatParser" "_source" "getEncoding" [] w s) y fun e s => Ex s "_interning" y fun i => On (w.ask "expat.ParserCreate" (e :: l) s [(cs "intern", i)]) y fun p s => y = (.ok .none, told [("self._parser", p)] s)
theorem create_iff {l w s y} : Create l w s y ↔ y = create l w s := by unfold create; simp only [bind_run]; exact got_iff (fun _ => give_iff) fun _ _ => ex_iff fun _ => on_iff fun _ _ => Iff.rfl
def reset : M V := do
  let n ← ex "_namespaces"
  let _ ← ifV n (do let _ ← create [st " "]; sets [("namespace_prefixes", .int 1), ("StartElementHandler", me "start_element_ns"), ("EndElementHandler", me "end_element_ns")])
    (do let _ ← create []; sets [("StartElementHandler", me "start_element"), ("EndElementHandler", me "end_element")])
  let _ ← call "self._reset_cont_handler"
  let _ ← sets [("UnparsedEntityDeclHandler", me "unparsed_entity_decl"), ("NotationDeclHandler", me "notation_decl"), ("StartNamespaceDeclHandler", me "start_namespace_decl"), ("EndNamespaceDeclHandler", me "end_namespace_decl")]
  set "self._decl_handler_prop" .none
  let l ← ex "_lex_handler_prop"
  let _ ← ifV l (call "self._reset_lex_handler_prop") (return .none)
  let _ ← sets [("ExternalEntityRefHandler", me "external_entity_ref")]
  let _ ← tryX (sets [("SkippedEntityHandler", me "skipped_entity_handler")]) ["AttributeError"] fun _ => return .none
  let _ ← onParser "SetParamEntityParsing" [.int 1]
  set "self._parsing" (.bool false)
  let e ← fresh .nil
  keep [("self._entity_stack", e)]
/-- 1 is expat.XML_PARAM_ENTITY_PARSING_UNLESS_STANDALONE. -/
def ResetAt (w : World) (s : S) (y : R V) : Prop := Ex s "_namespaces" y fun n =>
  Got (fun z => IfV n w s z (fun s => Got (Create [st " "] w s) z fun _ s => SetsAt w z [("namespace_prefixes", .int 1), ("StartElementHandler", cls "self.start_element_ns"), ("EndElementHandler", cls "self.end_element_ns")] s)
    fun s => Got (Create [] w s) z fun _ s => SetsAt w z [("StartElementHandler", cls "self.start_element"), ("EndElementHandler", cls "self.end_element")] s) y fun _ s =>
  On (w.ask "self._reset_cont_handler" [] s) y fun _ s =>
  Got (fun z => SetsAt w z [("UnparsedEntityDeclHandler", cls "self.unparsed_entity_decl"), ("NotationDeclHandler", cls "self.notation_decl"), ("StartNamespaceDeclHandler", cls "self.start_namespace_decl"), ("EndNamespaceDeclHandler", cls "self.end_namespace_decl")] s) y fun _ s =>
  ∀ s1, s1 = told [("self._decl_handler_prop", .none)] s → Ex s1 "_lex_handler_prop" y fun l => Got (fun z => IfV l w s1 z (fun s => z = w.ask "self._reset_lex_handler_prop" [] s) fun s => z = (.ok .none, s)) y fun _ s =>
  Got (fun z => SetsAt w z [("ExternalEntityRefHandler", cls "self.external_entity_ref")] s) y fun _ s =>
  Got (TryAt (fun z => SetsAt w z [("SkippedEntityHandler", cls "self.skipped_entity_handler")] s) ["AttributeError"] fun _ s z => z = (.ok .none, s)) y fun _ s =>
  Got (OnParser "SetParamEntityParsing" [.int 1] w s) y fun _ s => Fresh .nil (told [("self._parsing", .bool false)] s) y fun e s => y = (.ok .none, told [("self._entity_stack", e)] s)
theorem reset_iff {w s y} : ResetAt w s y ↔ y = reset w s := by
  unfold reset ResetAt; simp only [bind_run, set_run, then_ok, forall_eq]
  exact ex_iff fun _ => got_iff (fun _ => ifV_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => create_iff) fun _ _ => sets_iff _ _) fun _ => by rw [bind_run]; exact got_iff (fun _ => create_iff) fun _ _ => sets_iff _ _) fun _ _ => on_iff fun _ _ =>
    got_iff (fun _ => sets_iff _ _) fun _ _ => ex_iff fun _ => got_iff (fun _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl) fun _ _ => got_iff (fun _ => sets_iff _ _) fun _ _ => got_iff (fun _ => try_iff (fun _ => sets_iff _ _) fun _ _ _ => Iff.rfl) fun _ _ =>
    got_iff (fun _ => onParser_iff) fun _ _ => fresh_iff fun _ _ => Iff.rfl
def column : M V := do let p ← ex "_parser"; if p = .none then return .none else columnOf p
def line : M V := do let p ← ex "_parser"; if p = .none then return .int 1 else lineOf p
def ColumnAt (w : World) (s : S) (y : R V) : Prop := Ex s "_parser" y fun p => (p = .none → y = (.ok .none, s)) ∧ (¬p = .none → ColumnOf p w s y)
def LineAt (w : World) (s : S) (y : R V) : Prop := Ex s "_parser" y fun p => (p = .none → y = (.ok (.int 1), s)) ∧ (¬p = .none → LineOf p w s y)
theorem column_iff {w s y} : ColumnAt w s y ↔ y = column w s := by unfold column; rw [bind_run]; exact ex_iff fun _ => by rw [ite_run]; exact if_iff Iff.rfl columnOf_iff
theorem line_iff {w s y} : LineAt w s y ↔ y = line w s := by unfold line; rw [bind_run]; exact ex_iff fun _ => by rw [ite_run]; exact if_iff Iff.rfl lineOf_iff

/-! ### The handlers that pyexpat calls (:338-438) -/
def startEl (name attrs : V) : M V := do
  let f ← give "ExpatParser" "_cont_handler" ".startElement" []
  let a ← call "AttributesImpl" [attrs]
  quiet (callK f [name, a] [])
def StartElAt (name attrs : V) (w : World) (s : S) (y : R V) : Prop := Got (GiveAt "ExpatParser" "_cont_handler" ".startElement" [] w s) y fun f s => On (w.ask "AttributesImpl" [attrs] s) y fun a s => Quiet (CallK f [name, a] [] w s) y
theorem startEl_iff {n a w s y} : StartElAt n a w s y ↔ y = startEl n a w s := by unfold startEl; simp only [bind_run]; exact got_iff (fun _ => give_iff) fun _ _ => on_iff fun _ _ => quiet_iff fun _ => callK_iff
/-- `name.split()`, by its members, a list or a tuple, and the name of this type -/
def splitL (name : V) : M (String × List V) := do let v ← Po.splitV name; onSome (listOf v) (fun l => return ("list", l)) (onSome (Dt.tupleOf v) (fun l => return ("tuple", l)) (raise badShape))
def SplitL {β : Type} (name : V) (w : World) (s : S) (y : R β) (K : String × List V → S → Prop) : Prop := ∀ z, Po.SplitV name w s z → On z y fun v s => OnSome (listOf v) (fun l => K ("list", l) s) (OnSome (Dt.tupleOf v) (fun l => K ("tuple", l) s) (y = (.error badShape, s)))
theorem splitL_iff {β : Type} {n w s} {y : R β} {K} {k : String × List V → S → R β} (h : ∀ l s, K l s ↔ y = k l s) : SplitL n w s y K ↔ y = Then (splitL n w s) k := by
  unfold SplitL splitL; simp only [Po.splitV_iff, forall_eq, bind_run, then_then]
  exact on_iff fun v s => onSome_then (fun _ => h _ _) (onSome_then (fun _ => h _ _) Iff.rfl)
/-- The pair (URI or None, local name) of a name of expat: "name" has no namespace, "uri name" has the default prefix, "uri name prefix" has its own. -/
def pairOf (name : V) : List V → V | [_] => Dt.tupleV [.none, name] | [a, b, _] => Dt.tupleV [a, b] | l => Dt.tupleV l
def PairOf (name : V) (l : List V) (r : V) : Prop := (∀ a, l = [a] → r = Dt.tupleV [.none, name]) ∧ (∀ a b c, l = [a, b, c] → r = Dt.tupleV [a, b]) ∧ (l.length ≠ 1 → l.length ≠ 3 → r = Dt.tupleV l)
theorem pairOf_iff {n l r} : PairOf n l r ↔ r = pairOf n l := by
  unfold PairOf
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩ <;> simp [pairOf]
/-- One attribute: its pair and its qualified name. In "uri name prefix" the name stands in the middle; a name without blanks is its own qualified name. -/
def attrOf (name : V) (kind : String) (l : List V) : M (V × V) := match l with
  | [_] => return (Dt.tupleV [.none, name], name)
  | [a, b, c] => do let p ← strN c; let q ← strN b; return (Dt.tupleV [a, b], .str (p ++ (58 :: q)))
  | l => onSome l[1]? (fun q => return (Dt.tupleV l, q)) (raise (rangeX kind))
def AttrOf (name : V) (kind : String) (l : List V) (w : World) (s : S) (y : R (V × V)) : Prop := (∀ a, l = [a] → y = (.ok (Dt.tupleV [.none, name], name), s)) ∧
  (∀ a b c, l = [a, b, c] → StrN c w s y fun p s => StrN b w s y fun q s => y = (.ok (Dt.tupleV [a, b], .str (p ++ (cs ":" ++ q))), s)) ∧
  (l.length ≠ 1 → l.length ≠ 3 → (∀ q, l[1]? = some q → y = (.ok (Dt.tupleV l, q), s)) ∧ (l = [] → y = (.error (rangeX kind), s)))
theorem attrOf_iff {n i l w s y} : AttrOf n i l w s y ↔ y = attrOf n i l w s := by
  have three {a b c : V} : (StrN c w s y fun p s => StrN b w s y fun q s => y = (.ok (Dt.tupleV [a, b], .str (p ++ (cs ":" ++ q))), s)) ↔ y = attrOf n i [a, b, c] w s := by
    unfold attrOf; simp only [bind_run]; exact strN_iff fun _ _ => strN_iff fun _ _ => Iff.rfl
  unfold AttrOf
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
  · simp [attrOf, onSome, raise_run]
  · simp [attrOf, pure_run]
  · simp [attrOf, onSome, pure_run]
  · rw [← three]; exact ⟨fun q => q.2.1 a b c rfl, fun q => ⟨fun _ e => (by cases e), fun _ _ _ e => (by cases e; exact q), fun _ h => absurd rfl h⟩⟩
  · simp [attrOf, onSome, pure_run]
/-- startElementNS of the handler gets the pair, None, and a new AttributesNSImpl over two new dicts: from the pair of each attribute to its value, and to its qualified name. -/
def startElNS (n : Nat) (name attrs : V) : M V := do
  let l ← splitL name
  let r ← forA (← itemsM attrs) (fun x (d : List (V × V) × List (V × V)) => do
    let p ← unpack2 x
    let l ← splitL p.1
    let a ← attrOf p.1 l.1 l.2
    let _ ← hashAs "dict key" a.1
    fun _ s => (.ok (store (keyText s) a.1 p.2 d.1, store (keyText s) a.1 a.2 d.2), s)) n ([], [])
  let f ← give "ExpatParser" "_cont_handler" ".startElementNS" []
  let a ← call "AttributesNSImpl" [dictV r.1, dictV r.2]
  quiet (callK f [pairOf name l.2, .none, a] [])
def StartElNSAt (n : Nat) (name attrs : V) (w : World) (s : S) (y : R V) : Prop := SplitL name w s y fun l s => ∀ pair, PairOf name l.2 pair → Got (ItemsAt attrs w s) y fun it s =>
  Got (ForA it (fun x d s z => Unpack2 x w s z fun k v s => SplitL k w s z fun l s => Got (AttrOf k l.1 l.2 w s) z fun a s => Got (HashAs "dict key" a.1 w s) z fun _ s => ∀ d1, StoreAt (keyText s) d.1 a.1 v d1 → ∀ d2, StoreAt (keyText s) d.2 a.1 a.2 d2 → z = (.ok (d1, d2), s)) n ([], []) w s) y fun r s =>
  Got (GiveAt "ExpatParser" "_cont_handler" ".startElementNS" [] w s) y fun f s => On (w.ask "AttributesNSImpl" [dictV r.1, dictV r.2] s) y fun a s => Quiet (CallK f [pair, .none, a] [] w s) y
theorem startElNS_iff {n k a w s y} : StartElNSAt n k a w s y ↔ y = startElNS n k a w s := by
  unfold startElNS StartElNSAt; simp only [bind_run, pairOf_iff, forall_eq]
  exact splitL_iff fun _ _ => got_iff (fun _ => items_iff) fun _ _ => got_iff (fun _ => forA_iff fun _ d _ z => by
    simp only [bind_run]
    exact unpack2_iff fun _ v _ => splitL_iff fun _ _ => got_iff (fun _ => attrOf_iff) fun a _ => got_iff (fun _ => hashAs_iff) fun _ s =>
      (all_store (P := fun d1 => ∀ d2, StoreAt (keyText s) d.2 a.1 a.2 d2 → z = (.ok (d1, d2), s))).trans (all_store (P := fun d2 => z = (.ok (store (keyText s) a.1 v d.1, d2), s)))) fun _ _ =>
    got_iff (fun _ => give_iff) fun _ _ => on_iff fun _ _ => quiet_iff fun _ => callK_iff
theorem startElNS_settled (k a : V) : Settled fun n => startElNS n k a := settled fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (forA_le fun _ _ => le_refl _) fun _ => le_refl _
def endElNS (name : V) : M V := do let l ← splitL name; pass "ExpatParser" "_cont_handler" "endElementNS" [pairOf name l.2, .none]
def EndElNSAt (name : V) (w : World) (s : S) (y : R V) : Prop := SplitL name w s y fun l s => ∀ pair, PairOf name l.2 pair → PassAt "ExpatParser" "_cont_handler" "endElementNS" [pair, .none] w s y
theorem endElNS_iff {k w s y} : EndElNSAt k w s y ↔ y = endElNS k w s := by unfold endElNS EndElNSAt; simp only [bind_run, pairOf_iff, forall_eq]; exact splitL_iff fun _ _ => pass_iff
def startDoctype (name sysid pubid _internal : V) : M V := pass "ExpatParser" "_lex_handler_prop" "startDTD" [name, pubid, sysid]
def unparsedDecl (name _base sysid pubid notation_ : V) : M V := pass "ExpatParser" "_dtd_handler" "unparsedEntityDecl" [name, pubid, sysid, notation_]
def notationDecl (name _base sysid pubid : V) : M V := pass "ExpatParser" "_dtd_handler" "notationDecl" [name, pubid, sysid]
def skipped (name is_pe : V) : M V := do let n ← ifV is_pe (addM (st "%") name) (return name); pass "ExpatParser" "_cont_handler" "skippedEntity" [n]
def SkippedAt (name is_pe : V) (w : World) (s : S) (y : R V) : Prop := Got (fun z => IfV is_pe w s z (fun s => AddAt (st "%") name w s z) fun s => z = (.ok name, s)) y fun n s => PassAt "ExpatParser" "_cont_handler" "skippedEntity" [n] w s y
theorem skipped_iff {n p w s y} : SkippedAt n p w s y ↔ y = skipped n p w s := by unfold skipped; rw [bind_run]; exact got_iff (fun _ => ifV_iff (fun _ => add_iff) fun _ => Iff.rfl) fun _ _ => pass_iff
/-- What stands behind the parse of an entity: the parser and the source of before come back from the end of the stack. -/
def popped : M V := do
  let e ← ex "_entity_stack"
  let l ← heldAs listOf e
  lastly l (fun _ x => do
    let p ← unpack2 x
    let _ ← keep [("self._parser", p.1), ("self._source", p.2)]
    let e ← ex "_entity_stack"
    let l ← heldAs listOf e
    lastly l (fun a _ => do let _ ← writeTo e (V.list a); return .int 1) (raise (rangeX "list assignment"))) (raise (rangeX "list"))
def Popped (w : World) (s : S) (y : R V) : Prop := Ex s "_entity_stack" y fun e => HeldAs listOf e s y fun l => Lastly l (fun _ x => Unpack2 x w s y fun p v s => ∀ s1, s1 = told [("self._parser", p), ("self._source", v)] s →
  Ex s1 "_entity_stack" y fun e => HeldAs listOf e s1 y fun l => Lastly l (fun a _ => Got (WriteTo e (V.list a) s1) y fun _ s => y = (.ok (.int 1), s)) (y = (.error (rangeX "list assignment"), s1))) (y = (.error (rangeX "list"), s))
theorem popped_iff {w s y} : Popped w s y ↔ y = popped w s := by
  unfold popped Popped; simp only [bind_run, forall_eq]
  exact ex_iff fun _ => heldAs_iff fun _ => lastly_iff (fun _ _ => by
    simp only [bind_run, keep_run, then_ok]; exact unpack2_iff fun _ _ _ => ex_iff fun _ => heldAs_iff fun _ => lastly_iff (fun _ _ => by rw [bind_run]; exact got_iff (fun _ => writeTo_iff) fun _ _ => Iff.rfl) Iff.rfl) Iff.rfl
/-- external_entity_ref (:412-432): 1 without a look when the feature is off. The parse of the entity gives 0 for every exception, and then the parser, the source and the stack stay as they are. -/
def entityRef (n : Nat) (context _base sysid pubid : V) : M V := do
  let g ← ex "_external_ges"
  ifV g (do
    let src ← give "ExpatParser" "_ent_handler" "resolveEntity" [pubid, sysid]
    let i ← give "ExpatParser" "_source" "getSystemId" []
    let o ← ifV i (return i) (return st "")
    let src ← call "saxutils.prepare_input_source" [src, o]
    let e ← ex "_entity_stack"
    let p ← ex "_parser"
    let v ← ex "_source"
    let l ← heldAs listOf e
    let _ ← writeTo e (V.list (l ++ [Dt.tupleV [p, v]]))
    let p ← ex "_parser"
    let q ← ofParser "ExternalEntityParserCreate" p [context]
    let _ ← keep [("self._parser", q), ("self._source", src)]
    fun w s => Else (incrParse "ExpatParser" n src w s) ["BaseException"] (fun _ s => (.ok (.int 0), s)) fun _ s => popped w s) (return .int 1)
def EntityRefAt (n : Nat) (context _base sysid pubid : V) (w : World) (s : S) (y : R V) : Prop := Ex s "_external_ges" y fun g => IfV g w s y (fun s =>
  Got (GiveAt "ExpatParser" "_ent_handler" "resolveEntity" [pubid, sysid] w s) y fun src s => Got (GiveAt "ExpatParser" "_source" "getSystemId" [] w s) y fun i s => Got (fun z => IfV i w s z (fun s => z = (.ok i, s)) fun s => z = (.ok (st ""), s)) y fun o s =>
  On (w.ask "saxutils.prepare_input_source" [src, o] s) y fun src s => Ex s "_entity_stack" y fun e => Ex s "_parser" y fun p => Ex s "_source" y fun v => HeldAs listOf e s y fun l => Got (WriteTo e (V.list (l ++ [Dt.tupleV [p, v]])) s) y fun _ s =>
  Ex s "_parser" y fun p => Got (OfParser "ExternalEntityParserCreate" p [context] w s) y fun q s =>
  Tried (IncrParseAt "ExpatParser" n src w (told [("self._parser", q), ("self._source", src)] s)) ["BaseException"] y (fun _ s => y = (.ok (.int 0), s)) fun _ s => Popped w s y) fun s => y = (.ok (.int 1), s)
theorem entityRef_iff {n c b i p w s y} : EntityRefAt n c b i p w s y ↔ y = entityRef n c b i p w s := by
  unfold entityRef; rw [bind_run]
  exact ex_iff fun _ => ifV_iff (fun _ => by
    simp only [bind_run, keep_run, then_ok]
    exact got_iff (fun _ => give_iff) fun _ _ => got_iff (fun _ => give_iff) fun _ _ => got_iff (fun _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl) fun _ _ => on_iff fun _ _ => ex_iff fun _ => ex_iff fun _ => ex_iff fun _ => heldAs_iff fun _ =>
      got_iff (fun _ => writeTo_iff) fun _ _ => ex_iff fun _ => got_iff (fun _ => ofParser_iff) fun _ _ => tried_iff (fun _ => incrParse_iff) (fun _ _ => Iff.rfl) fun _ _ => popped_iff) fun _ => Iff.rfl
theorem le_else {p p' : M V} {c} {h : World → X → S → R V} {q : World → V → S → R V} (hc : ¬c.any fuelX.is = true) (hp : Le p p') : Le (fun w s => Else (p w s) c (h w) (q w)) (fun w s => Else (p' w s) c (h w) (q w)) := fun w s f => by
  dsimp only at f ⊢
  by_cases e : (p w s).1 = .error fuelX
  · exfalso; apply f; revert e; rcases p w s with ⟨e' | _, _⟩
    · intro e; cases e; unfold Else; dsimp only; rw [if_neg hc]
    · intro e; cases e
  · rw [hp w s e]
theorem entityRef_settled (c b i p : V) : Settled fun n => entityRef n c b i p := fun n m h => le_bind (le_refl _) fun _ => le_ifV (le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun src =>
  le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_else (p := incrParse "ExpatParser" n src) (p' := incrParse "ExpatParser" m src) (c := ["BaseException"]) (h := fun _ _ s => (.ok (.int 0), s)) (q := fun w _ s => popped w s) (by decide) (incrParse_settled _ _ n m h)) (le_refl _)

/-! ### Lib/xml/sax/__init__.py (:29-103) -/
/-- `parser = make_parser(); parser.setContentHandler(handler); parser.setErrorHandler(errorHandler)` -/
def ready (handler errorHandler : V) : M V := do
  let p ← call "make_parser"
  let _ ← method "setContentHandler" p [handler]
  let _ ← method "setErrorHandler" p [errorHandler]
  return p
def Ready (handler errorHandler : V) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop := On (w.ask "make_parser" [] s) y fun p s => Got (Method "setContentHandler" p [handler] [] w s) y fun _ s => Got (Method "setErrorHandler" p [errorHandler] [] w s) y fun _ s => K p s
theorem ready_iff {h e w s y} {K : V → S → Prop} {k : V → S → R V} (g : ∀ v s, K v s ↔ y = k v s) : Ready h e w s y K ↔ y = Then (ready h e w s) k := by
  unfold ready; simp only [bind_run, then_then]; exact on_iff fun _ _ => got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => method_iff) fun _ _ => g _ _
def parseIt (source handler errorHandler : V) : M V := do let p ← ready handler errorHandler; quiet (method "parse" p [source])
def ParseItAt (source handler errorHandler : V) (w : World) (s : S) (y : R V) : Prop := Ready handler errorHandler w s y fun p s => Quiet (Method "parse" p [source] [] w s) y
theorem parseIt_iff {v h e w s y} : ParseItAt v h e w s y ↔ y = parseIt v h e w s := by unfold parseIt; rw [bind_run]; exact ready_iff fun _ _ => quiet_iff fun _ => method_iff
/-- parseString: with None a new ErrorHandler() is made. The text or the bytes go to a new stream, which is the character or the byte stream of a new InputSource. -/
def parseString (string handler errorHandler : V) : M V := do
  let e ← (if errorHandler = .none then call "ErrorHandler" else return errorHandler : M V)
  let p ← ready handler e
  let i ← call "InputSource"
  let _ ← isA (isStr string) string (cls "str") (do let f ← method ".setCharacterStream" i []; let b ← call "io.StringIO" [string]; callK f [b] []) (do let f ← method ".setByteStream" i []; let b ← call "io.BytesIO" [string]; callK f [b] [])
  quiet (method "parse" p [i])
def ParseStringAt (string handler errorHandler : V) (w : World) (s : S) (y : R V) : Prop := Got (fun z => (errorHandler = .none → z = w.ask "ErrorHandler" [] s) ∧ (¬errorHandler = .none → z = (.ok errorHandler, s))) y fun e s => Ready handler e w s y fun p s =>
  On (w.ask "InputSource" [] s) y fun i s => Got (fun z => IsA (isStr string) string (cls "str") w s z (fun s => Got (Method ".setCharacterStream" i [] [] w s) z fun f s => On (w.ask "io.StringIO" [string] s) z fun b s => CallK f [b] [] w s z)
    fun s => Got (Method ".setByteStream" i [] [] w s) z fun f s => On (w.ask "io.BytesIO" [string] s) z fun b s => CallK f [b] [] w s z) y fun _ s => Quiet (Method "parse" p [i] [] w s) y
theorem parseString_iff {v h e w s y} : ParseStringAt v h e w s y ↔ y = parseString v h e w s := by
  unfold parseString; simp only [bind_run]
  exact got_iff (fun _ => by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl) fun _ _ => ready_iff fun _ _ => on_iff fun _ _ => got_iff (fun _ => isA_iff (fun _ => by simp only [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => on_iff fun _ _ => callK_iff)
    fun _ => by simp only [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => on_iff fun _ _ => callK_iff) fun _ _ => quiet_iff fun _ => method_iff
def noParsers : X := saxX "SAXReaderNotAvailable" (cs "No parsers found")
/-- The first name whose _create_parser gives a parser. An ImportError goes out when the module is there after all; else, and for SAXReaderNotAvailable, the next name is tried. -/
def firstOf : List V → M V
  | [] => raise noParsers
  | n :: l => fun w s => Else (call "_create_parser" [n] [] w s) ["ImportError", "SAXReaderNotAvailable"] (fun e s => if ["ImportError"].any e.is = true then (do let b ← call "in sys.modules" [n]; ifV b (raise e) (firstOf l) : M V) w s else firstOf l w s) fun v s => (.ok v, s)
def FirstOf (w : World) (y : R V) : List V → S → Prop
  | [], s => y = (.error noParsers, s)
  | n :: l, s => Or (w.ask "_create_parser" [n] s) ["ImportError", "SAXReaderNotAvailable"] y (fun e s => (["ImportError"].any e.is = true → On (w.ask "in sys.modules" [n] s) y fun b s => IfV b w s y (fun s => y = (.error e, s)) (FirstOf w y l)) ∧ (¬["ImportError"].any e.is = true → FirstOf w y l s)) fun v s => y = (.ok v, s)
theorem firstOf_iff {w y} : ∀ l s, FirstOf w y l s ↔ y = firstOf l w s
  | [], _ => Iff.rfl
  | n :: l, s => or_iff (fun _ _ => if_iff (by rw [bind_run]; exact on_iff fun _ _ => ifV_iff (fun _ => Iff.rfl) (firstOf_iff l)) (firstOf_iff l _)) fun _ _ => Iff.rfl
/-- The list of the module, as it is behind the reading of parser_list -/
def defaults (s : S) : Option (List V) := (s.attrs (cs "default_parser_list")).bind listOf
def makeParser (parser_list : V) : M V := do
  let l ← listM parser_list
  onSome (listOf l) (fun l w s => onSome (defaults s) (fun d => firstOf (l ++ d)) (raise badShape) w s) (raise badShape)
def MakeParserAt (parser_list : V) (w : World) (s : S) (y : R V) : Prop := Got (ListAt parser_list w s) y fun l s => OnSome (listOf l) (fun l => OnSome (defaults s) (fun d => FirstOf w y (l ++ d) s) (y = (.error badShape, s))) (y = (.error badShape, s))
theorem makeParser_iff {l w s y} : MakeParserAt l w s y ↔ y = makeParser l w s := by
  unfold makeParser; rw [bind_run]; exact got_iff (fun _ => list_iff) fun _ s => onSome_iff (p := fun l w s => onSome (defaults s) (fun d => firstOf (l ++ d)) (raise badShape) w s) (fun _ => onSome_iff (fun _ => firstOf_iff _ _) Iff.rfl) Iff.rfl
def createIt (name : V) : M V := do let m ← call "__import__" [name, dictV [], dictV [], V.list [st "create_parser"]]; method "create_parser" m []
def CreateItAt (name : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "__import__" [name, dictV [], dictV [], V.list [st "create_parser"]] s) y fun m s => Method "create_parser" m [] [] w s y
theorem createIt_iff {n w s y} : CreateItAt n w s y ↔ y = createIt n w s := by unfold createIt; rw [bind_run]; exact on_iff fun _ _ => method_iff
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx
