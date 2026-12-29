import PyLean.TextLibs.Sv.Shelf

/-! Lib/xml/sax/handler.py, _exceptions.py, xmlreader.py and the class XMLFilterBase of saxutils.py, in the frame of Pdb/Out.lean

What an object holds is in the state, by the name self.x; a handler, a reader, a locator, a stream and the mapping behind AttributesImpl are asked by calls whatever they are, also when the mapping is a plain dict. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv

/-! ### What the classes share -/
/-- An exception of _exceptions.py with its bases -/
def saxX (c : String) (t : T) : X := builtinX c (if c = "SAXException" then [] else if c = "SAXReaderNotAvailable" then ["SAXNotSupportedException", "SAXException"] else ["SAXException"]) t
/-- `return self.n` in a method of the class c -/
def field (c n : String) : M V := ownA ("self." ++ n) c
def FieldAt (c n : String) (_ : World) (s : S) (y : R V) : Prop := Own s ("self." ++ n) c y fun v => y = (.ok v, s)
theorem field_iff {c n w s y} : FieldAt c n w s y ↔ y = field c n w s := by
  have h := own_iff (w := w) (s := s) (n := "self." ++ n) (c := c) (y := y) (K := fun v => y = (.ok v, s)) (k := fun v s => (.ok v, s)) fun _ => Iff.rfl
  refine h.trans (iff_of_eq (congrArg (y = ·) ?_))
  unfold field; rcases ownA ("self." ++ n) c w s with ⟨_ | _, _⟩ <;> rfl
/-- `self.n = v` -/
def keep (l : List (String × V)) : M V := do puts (l.map fun x => (cs x.1, x.2)); return .none
/-- `self.a.m(args)`, whose answer is dropped, or given -/
def pass (c a m : String) (l : List V) : M V := do let h ← ownA ("self." ++ a) c; quiet (method m h l)
def PassAt (c a m : String) (l : List V) (w : World) (s : S) (y : R V) : Prop := Own s ("self." ++ a) c y fun h => Quiet (Method m h l [] w s) y
theorem pass_iff {c a m l w s y} : PassAt c a m l w s y ↔ y = pass c a m l w s := by unfold pass; rw [bind_run]; exact own_iff fun _ => quiet_iff fun _ => method_iff
def give (c a m : String) (l : List V) : M V := do let h ← ownA ("self." ++ a) c; method m h l
def GiveAt (c a m : String) (l : List V) (w : World) (s : S) (y : R V) : Prop := Own s ("self." ++ a) c y fun h => Method m h l [] w s y
theorem give_iff {c a m l w s y} : GiveAt c a m l w s y ↔ y = give c a m l w s := by unfold give; rw [bind_run]; exact own_iff fun _ => method_iff
/-- `"<what> '%s' not recognized" % name`: a tuple is taken apart. -/
def unknownX (what : String) (t : T) : X := saxX "SAXNotRecognizedException" (cs what ++ (cs " '" ++ (t ++ cs "' not recognized")))
def unknown (what : String) (name : V) : M V := do let t ← Dt.pctOne strN name; raise (unknownX what t)
def UnknownAt (what : String) (name : V) (w : World) (s : S) (y : R V) : Prop := Dt.PctOne (fun v K => StrN v w s y K) name s y fun t s => y = (.error (unknownX what t), s)
theorem unknown_iff {what n w s y} : UnknownAt what n w s y ↔ y = unknown what n w s := by unfold unknown; rw [bind_run]; exact Dt.pctOne_iff (w := w) (f := strN) (F := fun v K => StrN v w s y K) (fun _ _ _ h => strN_iff h) fun _ _ => Iff.rfl

/-! ### handler.py -/
/-- `raise exception` (:30-36): an exception object is raised as it is; what is no exception is a TypeError. A class has the mark of a missing shape. -/
def raiseIt (e : V) : M V := if isClass e = true then raise badShape else fun _ s => (.error (raised e s), s)
/-- What an object is as an exception is in the state: `raised by n` has the names of its classes and its text. -/
def RaiseAt (e : V) (_ : World) (s : S) (y : R V) : Prop := (isClass e = true → y = (.error badShape, s)) ∧ (¬isClass e = true →
  (∀ n (l : List T) t, e = .obj n → s.attrs (cs "raised by " ++ Bd.num n) = some (V.list [V.list (l.map .str), .str t]) → y = (.error ⟨l, t⟩, s)) ∧
  ((∀ n (l : List T) t, e = .obj n → s.attrs (cs "raised by " ++ Bd.num n) ≠ some (V.list [V.list (l.map .str), .str t])) → y = (.error (typeX (cs "exceptions must derive from BaseException")), s)))
theorem mapText {l : List V} {r : List T} : l.mapM textOf = some r ↔ l = r.map .str := by
  induction l generalizing r with
  | nil => constructor
           · intro h; cases h; rfl
           · intro h; cases r with | nil => rfl | cons _ _ => cases h
  | cons v l ih =>
    rw [List.mapM_cons]
    cases v with
    | str t =>
      cases h : l.mapM textOf with
      | none => exact ⟨fun q => (by cases q), fun q => by cases r with | nil => cases q | cons a b => rw [ih.2 (List.cons.inj q).2] at h; cases h⟩
      | some x => exact ⟨fun q => (by cases q; rw [ih.1 h]; rfl), fun q => by cases r with | nil => cases q | cons a b => cases (List.cons.inj q).1; rw [ih.2 (List.cons.inj q).2] at h; cases h; rfl⟩
    | _ => exact ⟨fun q => (by cases q), fun q => by cases r with | nil => cases q | cons a b => cases (List.cons.inj q).1⟩
theorem raised_is {n s l t} (h : s.attrs (cs "raised by " ++ Bd.num n) = some (V.list [V.list (l.map .str), .str t])) : raised (.obj n) s = ⟨l, t⟩ := by
  unfold raised; dsimp only; rw [h, Option.bind_some, members_list]; dsimp only; rw [members_list, Option.bind_some, mapText.2 rfl]
theorem raised_not {e s} (h : ∀ n (l : List T) t, e = .obj n → s.attrs (cs "raised by " ++ Bd.num n) ≠ some (V.list [V.list (l.map .str), .str t])) : raised e s = typeX (cs "exceptions must derive from BaseException") := by
  unfold raised
  split
  · rename_i n
    split
    · rename_i m t q
      split
      · rename_i l r
        refine absurd ?_ (h n l t rfl)
        obtain ⟨v, a, b⟩ := Option.bind_eq_some_iff.1 q
        obtain ⟨u, c, d⟩ := Option.bind_eq_some_iff.1 r
        rw [a, members_some b, members_some c, mapText.1 d]
      · rfl
    · rfl
  · rfl
theorem raiseIt_iff {e w s y} : RaiseAt e w s y ↔ y = raiseIt e w s := by
  unfold raiseIt; rw [ite_run]
  refine if_iff Iff.rfl ?_
  by_cases h : ∃ n, ∃ l : List T, ∃ t, e = .obj n ∧ s.attrs (cs "raised by " ++ Bd.num n) = some (V.list [V.list (l.map .str), .str t])
  · obtain ⟨n, l, t, rfl, h⟩ := h
    rw [raised_is h]
    refine ⟨fun q => q.1 n l t rfl h, fun q => ⟨fun n' l' t' e h' => ?_, fun q => absurd h (q n l t rfl)⟩⟩
    cases e
    rw [q, ← raised_is h, raised_is h']
  · have h : ∀ n (l : List T) t, e = .obj n → s.attrs (cs "raised by " ++ Bd.num n) ≠ some (V.list [V.list (l.map .str), .str t]) := fun n l t a b => h ⟨n, l, t, a, b⟩
    rw [raised_not h]
    exact ⟨fun q => q.2 h, fun q => ⟨fun n l t a b => absurd b (h n l t a), fun _ => q⟩⟩
/-- `print(exception)` (:40) -/
def warn (e : V) : M V := quiet (call "print" [e])
def WarnAt (e : V) (w : World) (s : S) (y : R V) : Prop := Quiet (· = w.ask "print" [e] s) y
theorem warn_iff {e w s y} : WarnAt e w s y ↔ y = warn e w s := quiet_iff fun _ => Iff.rfl
/-- `f"module {__name__!r} has no attribute {name!r}"` -/
def noMember (module : String) (t : T) : X := builtinX "AttributeError" [] (cs "module '" ++ (cs module ++ (cs "' has no attribute " ++ t)))
/-- The `__getattr__` of the module handler (:388-394) and of expatreader (:447-453) -/
def moduleAttr (module version : String) (name : V) : M V := do
  let b ← eqT name "version"
  ifV b (do let _ ← call "_deprecated" [st "version"] [(cs "remove", Dt.tupleV [.int 3, .int 20])]; return st version) (do let t ← reprN 9 name; raise (noMember module t))
def ModuleAttrAt (module version : String) (name : V) (w : World) (s : S) (y : R V) : Prop := Got (EqT name "version" w s) y fun b s => IfV b w s y
  (fun s => On (w.ask "_deprecated" [st "version"] s [(cs "remove", Dt.tupleV [.int 3, .int 20])]) y fun _ s => y = (.ok (st version), s)) fun s => ReprN w y 9 name s fun t s => y = (.error (noMember module t), s)
theorem moduleAttr_iff {m v n w s y} : ModuleAttrAt m v n w s y ↔ y = moduleAttr m v n w s := by
  unfold moduleAttr; rw [bind_run]
  exact got_iff (fun _ => eqT_iff) fun _ _ => ifV_iff (fun _ => by rw [bind_run]; exact on_iff fun _ _ => Iff.rfl) fun _ => by rw [bind_run]; exact reprN_iff 9 _ _ _ _ fun _ _ => Iff.rfl

/-! ### _exceptions.py -/
/-- SAXException.__init__ (:15-20); args is what Exception.__init__ sets. -/
def saxInit (msg exception : V) : M V := keep [("self._msg", msg), ("self._exception", exception), ("self.args", Dt.tupleV [msg])]
def told (l : List (String × V)) (s : S) : S := s.put (l.map fun x => (cs x.1, x.2))
theorem keep_run {l w s} : keep l w s = (.ok .none, told l s) := rfl
/-- SAXParseException.__init__ (:55-66): the locator is asked three times, each time as the attribute that it is then. -/
def parseInit (msg exception locator : V) : M V := do
  let _ ← saxInit msg exception
  set "self._locator" locator
  let a ← give "SAXParseException" "_locator" "getSystemId" []
  set "self._systemId" a
  let b ← give "SAXParseException" "_locator" "getColumnNumber" []
  set "self._colnum" b
  let c ← give "SAXParseException" "_locator" "getLineNumber" []
  set "self._linenum" c
  return .none
def ParseInitAt (msg exception locator : V) (w : World) (s : S) (y : R V) : Prop :=
  ∀ s0, s0 = told [("self._msg", msg), ("self._exception", exception), ("self.args", Dt.tupleV [msg]), ("self._locator", locator)] s →
  Got (GiveAt "SAXParseException" "_locator" "getSystemId" [] w s0) y fun a s => ∀ s1, s1 = told [("self._systemId", a)] s →
  Got (GiveAt "SAXParseException" "_locator" "getColumnNumber" [] w s1) y fun b s => ∀ s2, s2 = told [("self._colnum", b)] s →
  Got (GiveAt "SAXParseException" "_locator" "getLineNumber" [] w s2) y fun c s => y = (.ok .none, told [("self._linenum", c)] s)
theorem parseInit_iff {m e l w s y} : ParseInitAt m e l w s y ↔ y = parseInit m e l w s := by
  unfold parseInit saxInit ParseInitAt; simp only [bind_run, keep_run, set_run, then_ok, forall_eq]
  exact got_iff (fun _ => give_iff) fun _ _ => got_iff (fun _ => give_iff) fun _ _ => got_iff (fun _ => give_iff) fun _ _ => Iff.rfl
/-- What the method m of self gives, or d for None -/
def orElse (m : String) (d : V) : M V := do let v ← call m; if v = .none then return d else return v
def OrElse (m : String) (d : V) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop := On (w.ask m [] s) y fun v s => (v = .none → K d s) ∧ (¬v = .none → K v s)
theorem orElse_iff {m d w s y} {K : V → S → Prop} {k : V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : OrElse m d w s y K ↔ y = Then (orElse m d w s) k := by
  unfold orElse; rw [bind_run, then_then]
  exact on_iff fun v s => by rw [ite_run, then_ite]; exact if_iff (h _ _) (h _ _)
/-- SAXParseException.__str__ (:85-96): the compiler makes an f-string of `"%s:%s:%s: %s" % (...)`, so that self._msg is looked up only behind the texts of the three others. -/
def parseStr : M V := do
  let sysid ← orElse "self.getSystemId" (st "<unknown>")
  let linenum ← orElse "self.getLineNumber" (st "?")
  let colnum ← orElse "self.getColumnNumber" (st "?")
  let a ← strN sysid
  let b ← strN linenum
  let c ← strN colnum
  let msg ← ownA "self._msg" "SAXParseException"
  let d ← strN msg
  return .str (a ++ (58 :: (b ++ (58 :: (c ++ (cs ": " ++ d))))))
def ParseStrAt (w : World) (s : S) (y : R V) : Prop := OrElse "self.getSystemId" (st "<unknown>") w s y fun i s => OrElse "self.getLineNumber" (st "?") w s y fun n s => OrElse "self.getColumnNumber" (st "?") w s y fun c s =>
  StrN i w s y fun i s => StrN n w s y fun n s => StrN c w s y fun c s => Own s "self._msg" "SAXParseException" y fun m => StrN m w s y fun m s => y = (.ok (.str (i ++ (cs ":" ++ (n ++ (cs ":" ++ (c ++ (cs ": " ++ m))))))), s)
theorem parseStr_iff {w s y} : ParseStrAt w s y ↔ y = parseStr w s := by
  unfold parseStr; simp only [bind_run]
  exact orElse_iff fun _ _ => orElse_iff fun _ _ => orElse_iff fun _ _ => strN_iff fun _ _ => strN_iff fun _ _ => strN_iff fun _ _ => own_iff fun _ => strN_iff fun _ _ => Iff.rfl

/-! ### XMLReader, IncrementalParser (xmlreader.py:24-159), _test (:373-376) -/
/-- XMLReader.__init__ (:24-28): four new handlers -/
def readerInit : M V := do
  let a ← call "handler.ContentHandler"
  set "self._cont_handler" a
  let b ← call "handler.DTDHandler"
  set "self._dtd_handler" b
  let c ← call "handler.EntityResolver"
  set "self._ent_handler" c
  let d ← call "handler.ErrorHandler"
  set "self._err_handler" d
  return .none
def ReaderInitAt (w : World) (s : S) (y : R V) : Prop := On (w.ask "handler.ContentHandler" [] s) y fun a s => On (w.ask "handler.DTDHandler" [] (told [("self._cont_handler", a)] s)) y fun b s =>
  On (w.ask "handler.EntityResolver" [] (told [("self._dtd_handler", b)] s)) y fun c s => On (w.ask "handler.ErrorHandler" [] (told [("self._ent_handler", c)] s)) y fun d s => y = (.ok .none, told [("self._err_handler", d)] s)
theorem readerInit_iff {w s y} : ReaderInitAt w s y ↔ y = readerInit w s := by
  unfold readerInit; simp only [bind_run, set_run, then_ok]
  exact on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl
/-- IncrementalParser.__init__ (:111-113) -/
def incrInit (bufsize : V) : M V := do set "self._bufsize" bufsize; readerInit
def IncrInitAt (bufsize : V) (w : World) (s : S) (y : R V) : Prop := ReaderInitAt w (told [("self._bufsize", bufsize)] s) y
theorem incrInit_iff {b w s y} : IncrInitAt b w s y ↔ y = incrInit b w s := readerInit_iff
/-- `while buffer := file.read(self._bufsize): self.feed(buffer)`: read is looked up before the size is, each time. -/
def feeding (c : String) (file : V) : Nat → M V
  | 0 => raise fuelX
  | n + 1 => do
    let f ← method ".read" file []
    let k ← ownA "self._bufsize" c
    let b ← callK f [k] []
    ifV b (do let _ ← call "self.feed" [b]; feeding c file n) (return .none)
def Feeding (c : String) (file : V) (w : World) (y : R V) : Nat → S → Prop
  | 0, s => y = (.error fuelX, s)
  | n + 1, s => Got (Method ".read" file [] [] w s) y fun f s => Own s "self._bufsize" c y fun k => Got (CallK f [k] [] w s) y fun b s => IfV b w s y (fun s => On (w.ask "self.feed" [b] s) y fun _ s => Feeding c file w y n s) fun s => y = (.ok .none, s)
theorem feeding_iff {c f w y} : ∀ n s, Feeding c f w y n s ↔ y = feeding c f n w s
  | 0, _ => Iff.rfl
  | n + 1, s => by
    unfold Feeding feeding; simp only [bind_run]
    exact got_iff (fun _ => method_iff) fun _ _ => own_iff fun _ => got_iff (fun _ => callK_iff) fun _ _ => ifV_iff (fun _ => by rw [bind_run]; exact on_iff fun _ _ => feeding_iff n _) fun _ => Iff.rfl
theorem feeding_le {c f} : ∀ n, Le (feeding c f n) (feeding c f (n + 1))
  | 0 => le_none _
  | n + 1 => by
    rw [feeding, feeding.eq_2 c f (n + 1)]
    exact le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_ifV (le_bind (le_refl _) fun _ => feeding_le n) (le_refl _)
/-- IncrementalParser.parse (:115-125), called on a c -/
def incrParse (c : String) (n : Nat) (source : V) : M V := do
  let source ← call "saxutils.prepare_input_source" [source]
  let _ ← call "self.prepareParser" [source]
  let file ← method "getCharacterStream" source []
  let file ← (if file = .none then method "getByteStream" source [] else return file : M V)
  let _ ← feeding c file n
  quiet (call "self.close")
def IncrParseAt (c : String) (n : Nat) (source : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "saxutils.prepare_input_source" [source] s) y fun src s => On (w.ask "self.prepareParser" [src] s) y fun _ s =>
  Got (Method "getCharacterStream" src [] [] w s) y fun f s => Got (fun z => (f = .none → Method "getByteStream" src [] [] w s z) ∧ (¬f = .none → z = (.ok f, s))) y fun f s =>
  Got (fun z => Feeding c f w z n s) y fun _ s => Quiet (· = w.ask "self.close" [] s) y
theorem incrParse_iff {c n v w s y} : IncrParseAt c n v w s y ↔ y = incrParse c n v w s := by
  unfold incrParse; simp only [bind_run]
  exact on_iff fun _ _ => on_iff fun _ _ => got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => by rw [ite_run]; exact if_iff method_iff Iff.rfl) fun _ _ => got_iff (fun _ => feeding_iff _ _) fun _ _ => quiet_iff fun _ => Iff.rfl
theorem incrParse_settled (c : String) (v : V) : Settled fun n => incrParse c n v := settled fun n => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (feeding_le n) fun _ => le_refl _
def testAll : M V := do let _ ← call "XMLReader"; let _ ← call "IncrementalParser"; quiet (call "Locator")
def TestAt (w : World) (s : S) (y : R V) : Prop := On (w.ask "XMLReader" [] s) y fun _ s => On (w.ask "IncrementalParser" [] s) y fun _ s => Quiet (· = w.ask "Locator" [] s) y
theorem testAll_iff {w s y} : TestAt w s y ↔ y = testAll w s := by unfold testAll; simp only [bind_run]; exact on_iff fun _ _ => on_iff fun _ _ => quiet_iff fun _ => Iff.rfl
def notImplemented (t : String) : X := builtinX "NotImplementedError" ["RuntimeError"] (cs t)

/-! ### AttributesImpl, AttributesNSImpl (:276-370) -/
/-- `f(self.a, args)` for the mapping a, which is asked whatever it is -/
def asks (c a f : String) (l : List V) : M V := do let d ← ownA ("self." ++ a) c; call f (d :: l)
def AsksAt (c a f : String) (l : List V) (w : World) (s : S) (y : R V) : Prop := Own s ("self." ++ a) c y fun d => y = w.ask f (d :: l) s
theorem asks_iff {c a f l w s y} : AsksAt c a f l w s y ↔ y = asks c a f l w s := by unfold asks; rw [bind_run]; exact own_iff fun _ => Iff.rfl
/-- `list(self.a.f())` -/
def listed (c a f : String) : M V := do let v ← asks c a f []; call "list" [v]
def ListedAt (c a f : String) (w : World) (s : S) (y : R V) : Prop := Got (AsksAt c a f [] w s) y fun v s => y = w.ask "list" [v] s
theorem listed_iff {c a f w s y} : ListedAt c a f w s y ↔ y = listed c a f w s := by unfold listed; rw [bind_run]; exact got_iff (fun _ => asks_iff) fun _ _ => Iff.rfl
/-- `name in self._attrs` -/
def among (c : String) (name : V) : M V := do let d ← ownA "self._attrs" c; call "in" [name, d]
def AmongAt (c : String) (name : V) (w : World) (s : S) (y : R V) : Prop := Own s "self._attrs" c y fun d => y = w.ask "in" [name, d] s
theorem among_iff {c n w s y} : AmongAt c n w s y ↔ y = among c n w s := by unfold among; rw [bind_run]; exact own_iff fun _ => Iff.rfl
/-- getNameByQName, getQNameByName (:297-305) -/
def sameName (c : String) (name : V) : M V := do let b ← among c name; ifV b (return name) (noKey name)
def SameNameAt (c : String) (name : V) (w : World) (s : S) (y : R V) : Prop := Got (AmongAt c name w s) y fun b s => IfV b w s y (fun s => y = (.ok name, s)) fun s => NoKey name s y
theorem sameName_iff {c n w s y} : SameNameAt c n w s y ↔ y = sameName c n w s := by unfold sameName; rw [bind_run]; exact got_iff (fun _ => among_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl
def copied (c : String) (l : List String) : M V := do
  match l with
  | [a] => let x ← ownA ("self." ++ a) c; call "self.__class__" [x]
  | [a, b] => let x ← ownA ("self." ++ a) c; let y ← ownA ("self." ++ b) c; call "self.__class__" [x, y]
  | _ => raise badShape
/-- copy: a new object of the class of self over the same mappings, not over copies of them -/
def CopyAt (w : World) (s : S) (y : R V) : Prop := Own s "self._attrs" "AttributesImpl" y fun a => y = w.ask "self.__class__" [a] s
def CopyNSAt (w : World) (s : S) (y : R V) : Prop := Own s "self._attrs" "AttributesNSImpl" y fun a => Own s "self._qnames" "AttributesNSImpl" y fun q => y = w.ask "self.__class__" [a, q] s
theorem copy_iff {w s y} : CopyAt w s y ↔ y = copied "AttributesImpl" ["_attrs"] w s := own_iff (n := "self._attrs") fun _ => Iff.rfl
theorem copyNS_iff {w s y} : CopyNSAt w s y ↔ y = copied "AttributesNSImpl" ["_attrs", "_qnames"] w s := by
  unfold copied; dsimp only; rw [bind_run]; exact own_iff (n := "self._attrs") fun _ => by rw [bind_run]; exact own_iff (n := "self._qnames") fun _ => Iff.rfl

/-- `for x in v: ...` with a return in the body, which ends the loop: the body gives what is returned, or nothing. -/
def overR (body : V → M (Option V)) (rest : M V) : List V → M V | [] => rest | x :: l => do let r ← body x; onSome r (fun v => return v) (overR body rest l)
def nextR (it : V) (body : V → M (Option V)) (rest : M V) : Nat → M V
  | 0 => raise fuelX
  | n + 1 => fun w s => Else (call "next" [it] [] w s) ["StopIteration"] (fun _ s => rest w s) fun x s => Then (body x w s) fun r s => onSome r (fun v => return v) (nextR it body rest n) w s
def forR (v : V) (body : V → M (Option V)) (rest : M V) (n : Nat) : M V := match seqOf v with
  | some l => overR body rest l
  | none => if known v = true then raise (noIter v) else do let it ← call "iter" [v]; nextR it body rest n
def OverR (Body : V → S → R (Option V) → Prop) (Rest : S → Prop) (y : R V) : List V → S → Prop | [], s => Rest s | x :: l, s => Got (Body x s) y fun r s => OnSome r (fun v => y = (.ok v, s)) (OverR Body Rest y l s)
def NextR (it : V) (Body : V → S → R (Option V) → Prop) (Rest : S → Prop) (w : World) (y : R V) : Nat → S → Prop
  | 0, s => y = (.error fuelX, s)
  | n + 1, s => Or (w.ask "next" [it] s) ["StopIteration"] y (fun _ s => Rest s) fun x s => Got (Body x s) y fun r s => OnSome r (fun v => y = (.ok v, s)) (NextR it Body Rest w y n s)
def ForR (v : V) (Body : V → S → R (Option V) → Prop) (Rest : S → Prop) (n : Nat) (w : World) (s : S) (y : R V) : Prop := OnSome (seqOf v) (fun l => OverR Body Rest y l s)
  ((known v = true → y = (.error (noIter v), s)) ∧ (¬known v = true → On (w.ask "iter" [v] s) y fun it s => NextR it Body Rest w y n s))
theorem overR_iff {Body Rest body rest w y} (h : ∀ x s z, Body x s z ↔ z = body x w s) (k : ∀ s, Rest s ↔ y = rest w s) : ∀ l s, OverR Body Rest y l s ↔ y = overR body rest l w s
  | [], s => k s
  | x :: l, s => by unfold OverR overR; rw [bind_run]; exact got_iff (h x s) fun _ _ => onSome_iff (fun _ => Iff.rfl) (overR_iff h k l _)
theorem nextR_iff {it Body Rest body rest w y} (h : ∀ x s z, Body x s z ↔ z = body x w s) (k : ∀ s, Rest s ↔ y = rest w s) : ∀ n s, NextR it Body Rest w y n s ↔ y = nextR it body rest n w s
  | 0, _ => Iff.rfl
  | n + 1, s => or_iff (fun _ s => k s) fun _ _ => got_iff (h _ _) fun _ _ => onSome_iff (fun _ => Iff.rfl) (nextR_iff h k n _)
theorem forR_iff {v Body Rest body rest n w s y} (h : ∀ x s z, Body x s z ↔ z = body x w s) (k : ∀ s, Rest s ↔ y = rest w s) : ForR v Body Rest n w s y ↔ y = forR v body rest n w s := by
  refine (onSome_iff (p := fun l => overR body rest l) (q := if known v = true then raise (noIter v) else do let it ← call "iter" [v]; nextR it body rest n) (w := w) (s := s) (fun l => overR_iff h k l s) ?_).trans (iff_of_eq (congrArg (y = ·) ?_))
  · rw [ite_run]; exact if_iff Iff.rfl (by rw [bind_run]; exact on_iff fun _ _ => nextR_iff h k n _)
  · unfold forR; cases seqOf v <;> rfl
theorem nextR_le {it body rest} : ∀ n, Le (nextR it body rest n) (nextR it body rest (n + 1))
  | 0 => le_none _
  | n + 1 => fun w s q => by
    unfold nextR at q ⊢
    rcases e : call "next" [it] [] w s with ⟨x | b, s'⟩
    · rfl
    · rw [e] at q
      refine le_bind (p := body b) (p' := body b) (q := fun r => onSome r (fun v => return v) (nextR it body rest n)) (q' := fun r => onSome r (fun v => return v) (nextR it body rest (n + 1))) (le_refl _) (fun r => ?_) w s' q
      cases r with | none => exact nextR_le n | some _ => exact le_refl _
theorem forR_le {v body rest n} : Le (forR v body rest n) (forR v body rest (n + 1)) := by
  unfold forR; cases seqOf v with
  | some l => exact le_refl _
  | none => exact le_ite (le_refl _) (le_bind (le_refl _) fun _ => nextR_le n)
/-- `for (nsname, qname) in self._qnames.items(): if qname == name: ...`, and else KeyError(name) -/
def findQ (n : Nat) (name : V) (hit : V → M V) : M V := do
  let it ← asks "AttributesNSImpl" "_qnames" "items" []
  forR it (fun x => do let p ← unpack2 x; let b ← cmpM .eq p.2 name; ifV b (do let v ← hit p.1; return some v) (return none)) (noKey name) n
def FindQ (n : Nat) (name : V) (Hit : V → World → S → R V → Prop) (w : World) (s : S) (y : R V) : Prop := Got (AsksAt "AttributesNSImpl" "_qnames" "items" [] w s) y fun it s =>
  ForR it (fun x s z => Unpack2 x w s z fun ns q s => Got (CmpAt .eq q name w s) z fun b s => IfV b w s z (fun s => Got (Hit ns w s) z fun v s => z = (.ok (some v), s)) fun s => z = (.ok none, s)) (fun s => NoKey name s y) n w s y
theorem findQ_iff {n k Hit hit w s y} (h : ∀ v s z, Hit v w s z ↔ z = hit v w s) : FindQ n k Hit w s y ↔ y = findQ n k hit w s := by
  unfold findQ; rw [bind_run]
  exact got_iff (fun _ => asks_iff) fun _ _ => forR_iff (fun _ _ _ => by rw [bind_run]; exact unpack2_iff fun _ _ _ => by rw [bind_run]; exact got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => h _ _ _) fun _ _ => Iff.rfl) fun _ => Iff.rfl) fun _ => Iff.rfl
theorem findQ_settled (k : V) (hit : V → M V) : Settled fun n => findQ n k hit := settled fun _ => le_bind (le_refl _) fun _ => forR_le
/-- getValueByQName and getNameByQName of AttributesNSImpl (:349-361) -/
def valueByQ (n : Nat) (name : V) : M V := findQ n name fun ns => asks "AttributesNSImpl" "_attrs" "[]" [ns]
def ValueByQAt (n : Nat) (name : V) (w : World) (s : S) (y : R V) : Prop := FindQ n name (fun ns => AsksAt "AttributesNSImpl" "_attrs" "[]" [ns]) w s y
theorem valueByQ_iff {n k w s y} : ValueByQAt n k w s y ↔ y = valueByQ n k w s := findQ_iff fun _ _ _ => asks_iff
def nameByQ (n : Nat) (name : V) : M V := findQ n name fun ns => return ns
def NameByQAt (n : Nat) (name : V) (w : World) (s : S) (y : R V) : Prop := FindQ n name (fun ns _ s z => z = (.ok ns, s)) w s y
theorem nameByQ_iff {n k w s y} : NameByQAt n k w s y ↔ y = nameByQ n k w s := findQ_iff fun _ _ _ => Iff.rfl

/-! ### XMLFilterBase (saxutils.py:228-335) -/
def filterInit (parent : V) : M V := do let _ ← readerInit; keep [("self._parent", parent)]
def FilterInitAt (parent : V) (w : World) (s : S) (y : R V) : Prop := Got (ReaderInitAt w s) y fun _ s => y = (.ok .none, told [("self._parent", parent)] s)
theorem filterInit_iff {p w s y} : FilterInitAt p w s y ↔ y = filterInit p w s := by unfold filterInit; rw [bind_run]; exact got_iff (fun _ => readerInit_iff) fun _ _ => Iff.rfl
def filterParse (source : V) : M V := do
  let _ ← pass "XMLFilterBase" "_parent" "setContentHandler" [cls "self"]
  let _ ← pass "XMLFilterBase" "_parent" "setErrorHandler" [cls "self"]
  let _ ← pass "XMLFilterBase" "_parent" "setEntityResolver" [cls "self"]
  let _ ← pass "XMLFilterBase" "_parent" "setDTDHandler" [cls "self"]
  pass "XMLFilterBase" "_parent" "parse" [source]
/-- The parent, read anew each time, gets this filter for its four handlers and then the source. -/
def FilterParseAt (source : V) (w : World) (s : S) (y : R V) : Prop := let Tell (m : String) := PassAt "XMLFilterBase" "_parent" m [cls "self"] w
  Got (Tell "setContentHandler" s) y fun _ s => Got (Tell "setErrorHandler" s) y fun _ s => Got (Tell "setEntityResolver" s) y fun _ s => Got (Tell "setDTDHandler" s) y fun _ s => PassAt "XMLFilterBase" "_parent" "parse" [source] w s y
theorem filterParse_iff {v w s y} : FilterParseAt v w s y ↔ y = filterParse v w s := by
  unfold filterParse; simp only [bind_run]
  exact got_iff (fun _ => pass_iff) fun _ _ => got_iff (fun _ => pass_iff) fun _ _ => got_iff (fun _ => pass_iff) fun _ _ => got_iff (fun _ => pass_iff) fun _ _ => pass_iff
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx
