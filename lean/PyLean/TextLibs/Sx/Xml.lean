import PyLean.TextLibs.Sx.Gen

/-! Lib/xml/sax/saxutils.py: _gettextwriter (:71-110), XMLGenerator (:112-225) and prepare_input_source (:339-370) -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv

/-! ### Dicts and lists that are known by a number
The dicts of the prefixes are shared: `_current_context` is one of `_ns_contexts` at the start and after endPrefixMapping it is one that was in it. So an attribute has the number of its dict or list, and the state has what this holds. -/
def refV (i : Int) : V := V.list [cls "the object", .int i]
def refOf (v : V) : Option Int := match v with | .cons (.meth n) (.cons (.int i) .nil) => if n = cs "the object" then some i else none | _ => none
def place (i : Int) : T := cs "object " ++ Bd.num i
theorem refOf_ref {i} : refOf (refV i) = some i := rfl
/-- What the object r holds, read by f -/
def heldAs {α : Type} (f : V → Option α) (r : V) : M α := fun _ s => match ((refOf r).bind fun i => s.attrs (place i)).bind f with | some a => (.ok a, s) | none => (.error badShape, s)
def HeldAs {α β : Type} (f : V → Option α) (r : V) (s : S) (y : R β) (K : α → Prop) : Prop := (∀ a, ((refOf r).bind fun i => s.attrs (place i)).bind f = some a → K a) ∧ (((refOf r).bind fun i => s.attrs (place i)).bind f = none → y = (.error badShape, s))
theorem heldAs_iff {α β : Type} {f : V → Option α} {r w s} {y : R β} {K : α → Prop} {k : α → S → R β} (h : ∀ a, K a ↔ y = k a s) : HeldAs f r s y K ↔ y = Then (heldAs f r w s) k := by
  refine (optR_iff (p := fun a => k a s) (q := (.error badShape, s)) h Iff.rfl).trans (iff_of_eq (congrArg (y = ·) ?_))
  unfold heldAs; cases ((refOf r).bind fun i => s.attrs (place i)).bind f <;> rfl
/-- The object r holds v now. -/
def writeTo (r v : V) : M V := fun _ s => match refOf r with | some i => (.ok .none, s.put [(place i, v)]) | none => (.error badShape, s)
def WriteTo (r v : V) (s : S) (y : R V) : Prop := OnSome (refOf r) (fun i => y = (.ok .none, s.put [(place i, v)])) (y = (.error badShape, s))
theorem writeTo_iff {r v w s y} : WriteTo r v s y ↔ y = writeTo r v w s := by
  unfold writeTo WriteTo; cases refOf r with
  | some i => exact ⟨fun q => q.1 i rfl, fun q => ⟨fun _ e => (by cases e; exact q), fun e => by cases e⟩⟩
  | none => exact ⟨fun q => q.2 rfl, fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩
/-- A new dict or list: it has the next number, which no other one has. -/
def fresh (v : V) : M V := fun _ s => match (s.attrs (cs "the next object")).bind numOf with | some i => (.ok (refV i), s.put [(place i, v), (cs "the next object", .int (i + 1))]) | none => (.error badShape, s)
def Fresh {β : Type} (v : V) (s : S) (y : R β) (K : V → S → Prop) : Prop := (∀ i, (s.attrs (cs "the next object")).bind numOf = some i → K (refV i) (s.put [(place i, v), (cs "the next object", .int (i + 1))])) ∧ ((s.attrs (cs "the next object")).bind numOf = none → y = (.error badShape, s))
theorem fresh_iff {β : Type} {v w s} {y : R β} {K : V → S → Prop} {k : V → S → R β} (h : ∀ r s, K r s ↔ y = k r s) : Fresh v s y K ↔ y = Then (fresh v w s) k := by
  refine (optR_iff (p := fun i => k (refV i) (s.put [(place i, v), (cs "the next object", .int (i + 1))])) (q := (.error badShape, s)) (fun _ => h _ _) Iff.rfl).trans (iff_of_eq (congrArg (y = ·) ?_))
  unfold fresh; cases (s.attrs (cs "the next object")).bind numOf <;> rfl

/-! ### _gettextwriter -/
/-- A buffer that the function has made for io.TextIOWrapper: what an io.BufferedIOBase() has got, or a _wrapper with the class of out and a close of its own -/
def writerOf (l : List (V × V)) : V := V.list [cls "BufferedIOBase", dictV ((st "writable", cls "lambda: True") :: l)]
def wrapperOf (out c : V) : V := V.list [cls "_wrapper", out, c, cls "lambda: None"]
def lambdaNone : M V := return .none
def lambdaTrue : M V := return .bool true
/-- _wrapper.__getattr__(name) -/
def wrapperAttr (out name : V) : M V := call "getattr" [out, name]
def codecClasses : V := Dt.tupleV [cls "StreamWriter", cls "StreamReaderWriter"]
def textIO (buffer encoding : V) : M V := call "io.TextIOWrapper" [buffer] [(cs "encoding", encoding), (cs "errors", st "xmlcharrefreplace"), (cs "newline", st "\n"), (cs "write_through", .bool true)]
/-- `buffer.seekable = out.seekable; buffer.tell = out.tell`, up to an AttributeError -/
def seeks (out : V) (l : List (V × V)) : M (List (V × V)) := fun w s => Else (method ".seekable" out [] [] w s) ["AttributeError"] (fun _ s => (.ok l, s)) fun k s =>
  Else (method ".tell" out [] [] w s) ["AttributeError"] (fun _ s => (.ok (l ++ [(st "seekable", k)]), s)) fun t s => (.ok (l ++ [(st "seekable", k), (st "tell", t)]), s)
def Seeks (out : V) (l : List (V × V)) (w : World) (s : S) (y : R (List (V × V))) : Prop := Tried (Method ".seekable" out [] [] w s) ["AttributeError"] y (fun _ s => y = (.ok l, s)) fun k s =>
  Tried (Method ".tell" out [] [] w s) ["AttributeError"] y (fun _ s => y = (.ok (l ++ [(st "seekable", k)]), s)) fun t s => y = (.ok (l ++ [(st "seekable", k), (st "tell", t)]), s)
theorem seeks_iff {o l w s y} : Seeks o l w s y ↔ y = seeks o l w s := tried_iff (fun _ => method_iff) (fun _ _ => Iff.rfl) fun _ _ => tried_iff (fun _ => method_iff) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
def textWriter (out encoding : V) : M V := if out = .none then call "sys.stdout" else
  isA false out (cls "TextIOBase") (return out) <| isA false out codecClasses (return out) <| isA false out (cls "RawIOBase") (do
    let c ← method ".__class__" out []
    textIO (wrapperOf out c) encoding) (do
    let _ ← call "io.BufferedIOBase"
    let f ← method ".write" out []
    let l ← seeks out [(st "write", f)]
    textIO (writerOf l) encoding)
def TextWriterAt (out encoding : V) (w : World) (s : S) (y : R V) : Prop := (out = .none → y = w.ask "sys.stdout" [] s) ∧ (¬out = .none → IsA false out (cls "TextIOBase") w s y (fun s => y = (.ok out, s)) fun s => IsA false out codecClasses w s y (fun s => y = (.ok out, s)) fun s =>
  let Text (b : V) (s : S) : Prop := y = w.ask "io.TextIOWrapper" [b] s [(cs "encoding", encoding), (cs "errors", st "xmlcharrefreplace"), (cs "newline", st "\n"), (cs "write_through", .bool true)]
  IsA false out (cls "RawIOBase") w s y (fun s => Got (Method ".__class__" out [] [] w s) y fun c s => Text (wrapperOf out c) s) fun s =>
    On (w.ask "io.BufferedIOBase" [] s) y fun _ s => Got (Method ".write" out [] [] w s) y fun f s => Got (Seeks out [(st "write", f)] w s) y fun l s => Text (writerOf l) s)
theorem textWriter_iff {o e w s y} : TextWriterAt o e w s y ↔ y = textWriter o e w s := by
  unfold textWriter; rw [ite_run]
  exact if_iff Iff.rfl (isA_iff (fun _ => Iff.rfl) fun _ => isA_iff (fun _ => Iff.rfl) fun _ => isA_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => Iff.rfl) fun _ => by
    simp only [bind_run]; exact on_iff fun _ _ => got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => seeks_iff) fun _ _ => Iff.rfl)

/-! ### XMLGenerator -/
def gen (n : String) : M V := ownA ("self." ++ n) "XMLGenerator"
def Gen {β : Type} (s : S) (n : String) (y : R β) (K : V → Prop) : Prop := Own s ("self." ++ n) "XMLGenerator" y K
theorem gen_iff {β : Type} {n : String} {w : World} {s : S} {y : R β} {K : V → Prop} {k : V → S → R β} (h : ∀ v, K v ↔ y = k v s) : Gen s n y K ↔ y = Then (gen n w s) k := own_iff h
/-- `self._write(x)`: self._write is looked up before x is made. -/
def writeX (x : M V) : M V := do let f ← gen "_write"; let v ← x; quiet (callK f [v] [])
def WriteX (X : S → R V → Prop) (w : World) (s : S) (y : R V) : Prop := Gen s "_write" y fun f => Got (X s) y fun v s => Quiet (CallK f [v] [] w s) y
theorem writeX_iff {X : S → R V → Prop} {x : M V} {w s y} (h : ∀ s z, X s z ↔ z = x w s) : WriteX X w s y ↔ y = writeX x w s := by
  unfold writeX; simp only [bind_run]; exact gen_iff fun _ => got_iff (h s) fun _ _ => quiet_iff fun _ => callK_iff
/-- Text that is there -/
abbrev Is (t : T) (s : S) (z : R V) : Prop := z = (.ok (.str t), s)
/-- XMLGenerator.__init__ (:115-125) -/
def xmlInit (out encoding short : V) : M V := do
  let _ ← keep [("self._locator", .none)]
  let out ← textWriter out encoding
  let f ← method ".write" out []
  set "self._write" f
  let g ← method ".flush" out []
  set "self._flush" g
  let d ← fresh (dictV [])
  let l ← fresh (V.list [d])
  set "self._ns_contexts" l
  set "self._current_context" d
  let u ← fresh .nil
  keep [("self._undeclared_ns_maps", u), ("self._encoding", encoding), ("self._short_empty_elements", short), ("self._pending_start_element", .bool false)]
/-- One new dict is the only one of _ns_contexts and the current context as well. -/
def XmlInitAt (out encoding short : V) (w : World) (s : S) (y : R V) : Prop := Got (TextWriterAt out encoding w (told [("self._locator", .none)] s)) y fun out s => Got (Method ".write" out [] [] w s) y fun f s =>
  ∀ s1, s1 = told [("self._write", f)] s → Got (Method ".flush" out [] [] w s1) y fun g s => Fresh (dictV []) (told [("self._flush", g)] s) y fun d s => Fresh (V.list [d]) s y fun l s =>
  ∀ s2, s2 = told [("self._current_context", d)] (told [("self._ns_contexts", l)] s) → Fresh .nil s2 y fun u s =>
  y = (.ok .none, told [("self._undeclared_ns_maps", u), ("self._encoding", encoding), ("self._short_empty_elements", short), ("self._pending_start_element", .bool false)] s)
theorem xmlInit_iff {o e k w s y} : XmlInitAt o e k w s y ↔ y = xmlInit o e k w s := by
  unfold xmlInit XmlInitAt; simp only [bind_run, keep_run, set_run, then_ok, forall_eq]
  exact got_iff (fun _ => textWriter_iff) fun _ _ => got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => method_iff) fun _ _ => fresh_iff fun _ _ => fresh_iff fun _ _ => fresh_iff fun _ _ => Iff.rfl
def floatStr : X := typeX (cs "unsupported operand type(s) for +: 'float' and 'str'")
def strFloat : X := typeX (cs "can only concatenate str (not \"float\") to str")
/-- `a + b` where one of the two can be a float beside a text -/
def addF (a b : V) : M V := if (Dt.Ut.fltOf a).isSome = true ∧ (textOf b).isSome = true then raise floatStr else if (textOf a).isSome = true ∧ (Dt.Ut.fltOf b).isSome = true then raise strFloat else addM a b
def AddF (a b : V) (w : World) (s : S) (y : R V) : Prop := ((Dt.Ut.fltOf a).isSome = true ∧ (textOf b).isSome = true → y = (.error floatStr, s)) ∧ (¬((Dt.Ut.fltOf a).isSome = true ∧ (textOf b).isSome = true) →
  ((textOf a).isSome = true ∧ (Dt.Ut.fltOf b).isSome = true → y = (.error strFloat, s)) ∧ (¬((textOf a).isSome = true ∧ (Dt.Ut.fltOf b).isSome = true) → AddAt a b w s y))
theorem addF_iff {a b w s y} : AddF a b w s y ↔ y = addF a b w s := by unfold addF; simp only [ite_run]; exact if_iff Iff.rfl (if_iff Iff.rfl add_iff)
def xmlNs : String := "http://www.w3.org/XML/1998/namespace"
/-- _qname (:127-142) -/
def qname (name : V) : M V := do
  let ns ← Po.nth 0 name
  ifN ns (do
    let ns ← Po.nth 0 name
    let b ← cmpM .eq (st xmlNs) ns
    ifV b (do let l ← Po.nth 1 name; addF (st "xml:") l) (do
      let c ← gen "_current_context"
      let k ← Po.nth 0 name
      let _ ← hashK k
      let d ← heldAs pairsOf c
      let r ← (fun _ s => (.ok (findBy (sameKey s k) d), s) : M (Option V))
      onSome r (fun prefix_ => ifV prefix_ (do let p ← addF prefix_ (st ":"); let l ← Po.nth 1 name; addF p l) (Po.nth 1 name)) (noKey k))) (Po.nth 1 name)
/-- name[0] is read anew each time; the current context is taken before the key is hashed. -/
def QnameAt (name : V) (w : World) (s : S) (y : R V) : Prop := Got (Po.Nth 0 name w s) y fun ns s => IfN ns w s y (fun s => Got (Po.Nth 0 name w s) y fun ns s => Got (CmpAt .eq (st "http://www.w3.org/XML/1998/namespace") ns w s) y fun b s =>
  IfV b w s y (fun s => Got (Po.Nth 1 name w s) y fun l s => AddF (st "xml:") l w s y) fun s => Gen s "_current_context" y fun c => Got (Po.Nth 0 name w s) y fun k s => Got (HashK k w s) y fun _ s => HeldAs pairsOf c s y fun d =>
    FindBy (SameKey s k) d (fun p => IfV p w s y (fun s => Got (AddF p (st ":") w s) y fun p s => Got (Po.Nth 1 name w s) y fun l s => AddF p l w s y) (Po.Nth 1 name w · y)) (NoKey k s y)) (Po.Nth 1 name w · y)
theorem qname_iff {n w s y} : QnameAt n w s y ↔ y = qname n w s := by
  unfold qname; rw [bind_run]
  exact got_iff (fun _ => Po.nth_iff) fun _ _ => ifN_iff (fun _ => by
    simp only [bind_run]
    exact got_iff (fun _ => Po.nth_iff) fun _ _ => got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => Po.nth_iff) fun _ _ => addF_iff) fun _ => by
      simp only [bind_run]
      refine gen_iff fun _ => got_iff (fun _ => Po.nth_iff) fun k _ => got_iff (fun _ => hashK_iff) fun _ s => heldAs_iff fun d => ?_
      rw [then_ok]
      refine (findBy_iff sameKey_iff (p := fun p => (ifV p (do let p ← addF p (st ":"); let l ← Po.nth 1 n; addF p l) (Po.nth 1 n) : M V) w s) (q := (noKey k : M V) w s) (fun _ => ifV_iff (fun _ => by simp only [bind_run]; exact got_iff (fun _ => addF_iff) fun _ _ => got_iff (fun _ => Po.nth_iff) fun _ _ => addF_iff) fun _ => Po.nth_iff) Iff.rfl d).trans (iff_of_eq (congrArg (y = ·) ?_))
      cases findBy (sameKey s k) d <;> rfl) fun _ => Po.nth_iff
/-- _finish_pending_start_element (:144-147); endElement is not looked at. -/
def finishTag (_ : V) : M V := do
  let p ← gen "_pending_start_element"
  ifV p (do let _ ← writeX (return st ">"); keep [("self._pending_start_element", .bool false)]) (return .none)
def FinishAt (_ : V) (w : World) (s : S) (y : R V) : Prop := Gen s "_pending_start_element" y fun p => IfV p w s y (fun s => Got (WriteX (Is (cs ">")) w s) y fun _ s => y = (.ok .none, told [("self._pending_start_element", .bool false)] s)) fun s => y = (.ok .none, s)
theorem finish_iff {e w s y} : FinishAt e w s y ↔ y = finishTag e w s := by
  unfold finishTag; rw [bind_run]; exact gen_iff fun _ => ifV_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => writeX_iff fun _ _ => Iff.rfl) fun _ _ => Iff.rfl) fun _ => Iff.rfl
def startDoc : M V := writeX (do let e ← gen "_encoding"; wrapS (cs "<?xml version=\"1.0\" encoding=\"") e (cs "\"?>\n"))
def StartDocAt (w : World) (s : S) (y : R V) : Prop := WriteX (fun s z => Gen s "_encoding" z fun e => WrapS (cs "<?xml version=\"1.0\" encoding=\"") e (cs "\"?>\n") w s z) w s y
theorem startDoc_iff {w s y} : StartDocAt w s y ↔ y = startDoc w s := writeX_iff fun _ _ => by rw [bind_run]; exact gen_iff fun _ => wrapS_iff
def endDoc : M V := do let f ← gen "_flush"; quiet (callK f [] [])
def EndDocAt (w : World) (s : S) (y : R V) : Prop := Gen s "_flush" y fun f => Quiet (CallK f [] [] w s) y
theorem endDoc_iff {w s y} : EndDocAt w s y ↔ y = endDoc w s := by unfold endDoc; rw [bind_run]; exact gen_iff fun _ => quiet_iff fun _ => callK_iff
/-- startPrefixMapping (:158-161): a copy of the current dict goes to _ns_contexts, and the pair into the current one itself. -/
def startPrefix (prefix_ uri : V) : M V := do
  let l ← gen "_ns_contexts"
  let c ← gen "_current_context"
  let d ← heldAs pairsOf c
  let n ← fresh (dictV d)
  let m ← heldAs listOf l
  let _ ← writeTo l (V.list (m ++ [n]))
  let c ← gen "_current_context"
  let _ ← hashK uri
  let d ← heldAs pairsOf c
  let _ ← (fun w s => writeTo c (dictV (storeBy (sameKey s uri) uri prefix_ d)) w s : M V)
  let u ← gen "_undeclared_ns_maps"
  let m ← heldAs listOf u
  writeTo u (V.list (m ++ [Dt.tupleV [prefix_, uri]]))
def StartPrefixAt (prefix_ uri : V) (w : World) (s : S) (y : R V) : Prop := Gen s "_ns_contexts" y fun l => Gen s "_current_context" y fun c => HeldAs pairsOf c s y fun d => Fresh (dictV d) s y fun n s => HeldAs listOf l s y fun m => Got (WriteTo l (V.list (m ++ [n])) s) y fun _ s =>
  Gen s "_current_context" y fun c => Got (HashK uri w s) y fun _ s => HeldAs pairsOf c s y fun d => ∀ r, StoreBy (SameKey s uri) d uri prefix_ r → Got (WriteTo c (dictV r) s) y fun _ s =>
  Gen s "_undeclared_ns_maps" y fun u => HeldAs listOf u s y fun m => WriteTo u (V.list (m ++ [Dt.tupleV [prefix_, uri]])) s y
theorem startPrefix_iff {p u w s y} : StartPrefixAt p u w s y ↔ y = startPrefix p u w s := by
  unfold startPrefix; simp only [bind_run]
  exact gen_iff fun _ => gen_iff fun _ => heldAs_iff fun _ => fresh_iff fun _ _ => heldAs_iff fun _ => got_iff (fun _ => writeTo_iff) fun _ _ => gen_iff fun _ => got_iff (fun _ => hashK_iff) fun _ s => heldAs_iff fun d =>
    (all_storeBy (P := fun r => Got (WriteTo _ (dictV r) s) y fun _ s => Gen s "_undeclared_ns_maps" y fun u => HeldAs listOf u s y fun m => WriteTo u (V.list (m ++ [Dt.tupleV [_, _]])) s y)).trans
      (got_iff (fun _ => writeTo_iff) fun _ _ => gen_iff fun _ => heldAs_iff fun _ => writeTo_iff)
/-- endPrefixMapping (:163-165); the prefix is not looked at. -/
def endPrefix (_ : V) : M V := do
  let l ← gen "_ns_contexts"
  let m ← heldAs listOf l
  onSome m.getLast? (fun c => do set "self._current_context" c; let _ ← writeTo l (V.list m.dropLast); return .none) (raise (rangeX "list"))
def EndPrefixAt (_ : V) (_ : World) (s : S) (y : R V) : Prop := Gen s "_ns_contexts" y fun l => HeldAs listOf l s y fun m => (∀ a c, m = a ++ [c] → Got (WriteTo l (V.list a) (told [("self._current_context", c)] s)) y fun _ s => y = (.ok .none, s)) ∧ (m = [] → y = (.error (rangeX "list"), s))
theorem endPrefix_iff {p w s y} : EndPrefixAt p w s y ↔ y = endPrefix p w s := by
  unfold endPrefix; simp only [bind_run]
  refine gen_iff fun l => heldAs_iff fun m => ?_
  rcases List.eq_nil_or_concat m with rfl | ⟨a, c, rfl⟩
  · exact ⟨fun q => q.2 rfl, fun q => ⟨fun a c e => (by simp at e), fun _ => q⟩⟩
  · rw [List.concat_eq_append, List.getLast?_concat, List.dropLast_concat]
    have h : (Got (WriteTo l (V.list a) (told [("self._current_context", c)] s)) y fun _ s => y = (.ok .none, s)) ↔ y = (do set "self._current_context" c; let _ ← writeTo l (V.list a); return .none : M V) w s := got_iff (fun _ => writeTo_iff) fun _ _ => Iff.rfl
    exact ⟨fun q => h.1 (q.1 a c rfl), fun q => ⟨fun a' c' e => (by obtain ⟨h1, h2⟩ := List.append_inj' e rfl; cases h1; cases h2; exact h.2 q), fun e => by simp at e⟩⟩
/-- `'<' + self._qname(name)`, `' %s=%s' % (name, quoteattr(value))`: the text of the name is made before the value is quoted. -/
def pairText (lead : String) (n : Nat) (key : M V) (value : V) : M V := do
  let k ← key
  let a ← strN k
  let q ← quote n value
  let b ← strN q
  return .str (cs lead ++ (a ++ (cs "=" ++ b)))
def PairText (lead : String) (n : Nat) (Key : S → R V → Prop) (value : V) (w : World) (s : S) (y : R V) : Prop := Got (Key s) y fun k s => StrN k w s y fun a s => Got (QuoteEAt n (dictV []) value w s) y fun q s => StrN q w s y fun b s => y = (.ok (.str (cs lead ++ (a ++ (cs "=" ++ b)))), s)
theorem pairText_iff {l n Key key v w s y} (h : ∀ s z, Key s z ↔ z = key w s) : PairText l n Key v w s y ↔ y = pairText l n key v w s := by
  unfold pairText; simp only [bind_run]; exact got_iff (h s) fun _ _ => strN_iff fun _ _ => got_iff (fun _ => quoteE_iff) fun _ _ => strN_iff fun _ _ => Iff.rfl
theorem pairText_le {l n k v} : Le (pairText l n k v) (pairText l (n + 1) k v) := le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind quoteE_le fun _ => le_refl _
theorem writeX_le {x x' : M V} (h : Le x x') : Le (writeX x) (writeX x') := le_bind (le_refl _) fun _ => le_bind h fun _ => le_refl _
/-- The attributes and the end of the tag, which waits when _short_empty_elements is true -/
def attrsAll (n : Nat) (key : V → M V) (attrs : V) : M V := do
  let _ ← forA (← itemsM attrs) (fun x _ => do let p ← unpack2 x; writeX (pairText " " n (key p.1) p.2)) n .none
  let b ← gen "_short_empty_elements"
  ifV b (keep [("self._pending_start_element", .bool true)]) (writeX (return st ">"))
def AttrsAll (n : Nat) (Key : V → S → R V → Prop) (attrs : V) (w : World) (s : S) (y : R V) : Prop := Got (ItemsAt attrs w s) y fun it s => Got (ForA it (fun x _ s z => Unpack2 x w s z fun k v s => WriteX (PairText " " n (Key k) v w) w s z) n .none w s) y fun _ s =>
  Gen s "_short_empty_elements" y fun b => IfV b w s y (fun s => y = (.ok .none, told [("self._pending_start_element", .bool true)] s)) (WriteX (Is (cs ">")) w · y)
theorem attrsAll_iff {n Key key a w s y} (h : ∀ k s z, Key k s z ↔ z = key k w s) : AttrsAll n Key a w s y ↔ y = attrsAll n key a w s := by
  unfold attrsAll; simp only [bind_run]
  exact got_iff (fun _ => items_iff) fun _ _ => got_iff (fun _ => forA_iff fun _ _ _ _ => by rw [bind_run]; exact unpack2_iff fun _ _ _ => writeX_iff fun _ _ => pairText_iff (h _)) fun _ _ => gen_iff fun _ => ifV_iff (fun _ => Iff.rfl) fun _ => writeX_iff fun _ _ => Iff.rfl
theorem attrsAll_le {n k a} : Le (attrsAll n k a) (attrsAll (n + 1) k a) := le_bind (le_refl _) fun _ => le_bind (forA_le fun _ _ => le_bind (le_refl _) fun _ => writeX_le pairText_le) fun _ => le_refl _
def startElement (n : Nat) (name attrs : V) : M V := do
  let _ ← call "self._finish_pending_start_element"
  let _ ← writeX (addM (st "<") name)
  attrsAll n (fun k => return k) attrs
def StartElementAt (n : Nat) (name attrs : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._finish_pending_start_element" [] s) y fun _ s => Got (WriteX (AddAt (st "<") name w) w s) y fun _ s => AttrsAll n (fun k s z => z = (.ok k, s)) attrs w s y
theorem startElement_iff {n k a w s y} : StartElementAt n k a w s y ↔ y = startElement n k a w s := by
  unfold startElement; simp only [bind_run]; exact on_iff fun _ _ => got_iff (fun _ => writeX_iff fun _ _ => add_iff) fun _ _ => attrsAll_iff fun _ _ _ => Iff.rfl
theorem startElement_settled (k a : V) : Settled fun n => startElement n k a := settled fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => attrsAll_le
/-- `if self._pending_start_element: ... '/>' ... else: self._write('</%s>' % name)` -/
def endTag (name : M V) : M V := do
  let p ← gen "_pending_start_element"
  ifV p (do let _ ← writeX (return st "/>"); keep [("self._pending_start_element", .bool false)]) (writeX (do let k ← name; wrapS (cs "</") k (cs ">")))
def EndTag (Name : S → R V → Prop) (w : World) (s : S) (y : R V) : Prop := Gen s "_pending_start_element" y fun p => IfV p w s y (fun s => Got (WriteX (Is (cs "/>")) w s) y fun _ s => y = (.ok .none, told [("self._pending_start_element", .bool false)] s))
  (WriteX (fun s z => Got (Name s) z fun k s => WrapS (cs "</") k (cs ">") w s z) w · y)
theorem endTag_iff {Name name w s y} (h : ∀ s z, Name s z ↔ z = name w s) : EndTag Name w s y ↔ y = endTag name w s := by
  unfold endTag; rw [bind_run]
  exact gen_iff fun _ => ifV_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => writeX_iff fun _ _ => Iff.rfl) fun _ _ => Iff.rfl) fun _ => writeX_iff fun _ _ => by rw [bind_run]; exact got_iff (h _) fun _ _ => wrapS_iff
def endElement (name : V) : M V := endTag (return name)
def EndElementAt (name : V) : World → S → R V → Prop := EndTag fun s z => z = (.ok name, s)
theorem endElement_iff {k w s y} : EndElementAt k w s y ↔ y = endElement k w s := endTag_iff fun _ _ => Iff.rfl
def endElementNS (name _qname : V) : M V := endTag (call "self._qname" [name])
def EndElementNSAt (name _qname : V) (w : World) : S → R V → Prop := EndTag (fun s z => z = w.ask "self._qname" [name] s) w
theorem endElementNS_iff {k q w s y} : EndElementNSAt k q w s y ↔ y = endElementNS k q w s := endTag_iff fun _ _ => Iff.rfl
/-- `for prefix, uri in self._undeclared_ns_maps`: the list u is read anew for each turn, so that one that grows in the loop has more turns. -/
def undeclared (n : Nat) (u : V) : Nat → Nat → M V
  | 0, _ => raise fuelX
  | k + 1, i => do
    let l ← heldAs listOf u
    onSome l[i]? (fun x => do
      let p ← unpack2 x
      let _ ← ifV p.1 (writeX (pairText " xmlns:" n (return p.1) p.2)) (writeX (do let q ← quote n p.2; wrapS (cs " xmlns=") q []))
      undeclared n u k (i + 1)) (return .none)
def Undeclared (n : Nat) (u : V) (w : World) (y : R V) : Nat → Nat → S → Prop
  | 0, _, s => y = (.error fuelX, s)
  | k + 1, i, s => HeldAs listOf u s y fun l => OnSome l[i]? (fun x => Unpack2 x w s y fun p v s => Got (fun z => IfV p w s z (WriteX (PairText " xmlns:" n (fun s z => z = (.ok p, s)) v w) w · z) (WriteX (fun s z => Got (QuoteEAt n (dictV []) v w s) z fun q s => WrapS (cs " xmlns=") q [] w s z) w · z)) y fun _ s =>
    Undeclared n u w y k (i + 1) s) (y = (.ok .none, s))
theorem undeclared_iff {n u w y} : ∀ k i s, Undeclared n u w y k i s ↔ y = undeclared n u k i w s
  | 0, _, _ => Iff.rfl
  | k + 1, i, s => by
    unfold Undeclared undeclared; rw [bind_run]
    exact heldAs_iff fun _ => onSome_iff (fun _ => by
      simp only [bind_run]
      exact unpack2_iff fun _ _ _ => got_iff (fun _ => ifV_iff (fun _ => writeX_iff fun _ _ => pairText_iff fun _ _ => Iff.rfl) fun _ => writeX_iff fun _ _ => by rw [bind_run]; exact got_iff (fun _ => quoteE_iff) fun _ _ => wrapS_iff) fun _ _ => undeclared_iff k _ _) Iff.rfl
theorem undeclared_le {n u} : ∀ k i, Le (undeclared n u k i) (undeclared (n + 1) u (k + 1) i)
  | 0, _ => le_none _
  | k + 1, i => by
    rw [undeclared, undeclared.eq_2 (n + 1) u i (k + 1)]
    exact le_bind (le_refl _) fun _ => le_onSome (fun _ => le_bind (le_refl _) fun _ => le_bind (le_ifV (writeX_le pairText_le) (writeX_le (le_bind quoteE_le fun _ => le_refl _))) fun _ => undeclared_le k _) (le_refl _)
/-- startElementNS (:184-200); qname is not looked at. -/
def startElementNS (n : Nat) (name _qname attrs : V) : M V := do
  let _ ← call "self._finish_pending_start_element"
  let _ ← writeX (do let q ← call "self._qname" [name]; addM (st "<") q)
  let u ← gen "_undeclared_ns_maps"
  let _ ← undeclared n u n 0
  let e ← fresh .nil
  set "self._undeclared_ns_maps" e
  attrsAll n (fun k => call "self._qname" [k]) attrs
def StartElementNSAt (n : Nat) (name _qname attrs : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._finish_pending_start_element" [] s) y fun _ s => Got (WriteX (fun s z => On (w.ask "self._qname" [name] s) z fun q s => AddAt (st "<") q w s z) w s) y fun _ s =>
  Gen s "_undeclared_ns_maps" y fun u => Got (fun z => Undeclared n u w z n 0 s) y fun _ s => Fresh .nil s y fun e s => AttrsAll n (fun k s z => z = w.ask "self._qname" [k] s) attrs w (told [("self._undeclared_ns_maps", e)] s) y
theorem startElementNS_iff {n k q a w s y} : StartElementNSAt n k q a w s y ↔ y = startElementNS n k q a w s := by
  unfold startElementNS; simp only [bind_run, set_run, then_ok]
  exact on_iff fun _ _ => got_iff (fun _ => writeX_iff fun _ _ => by rw [bind_run]; exact on_iff fun _ _ => add_iff) fun _ _ => gen_iff fun _ => got_iff (fun _ => undeclared_iff _ _ _) fun _ _ => fresh_iff fun _ _ => attrsAll_iff fun _ _ _ => Iff.rfl
theorem startElementNS_settled (k q a : V) : Settled fun n => startElementNS n k q a := settled fun n => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (undeclared_le n 0) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => attrsAll_le
/-- `str(content, encoding)` for a content that is no text -/
def noEncoding (e : V) : X := typeX (cs "str() argument 'encoding' must be str, not " ++ kindOf e)
def strOf (v e : V) : M V := if known e = true ∧ ¬isStr e = true then raise (noEncoding e) else if known e = true then
  onSome (rawOf v) (fun t => bytesAs t (codecOf e)) (if known v = true then raise (typeX (cs "decoding to str: need a bytes-like object, " ++ (kindOf v ++ cs " found"))) else call "str" [v, e]) else call "str" [v, e]
def StrOf (v e : V) (w : World) (s : S) (y : R V) : Prop := (known e = true ∧ ¬isStr e = true → y = (.error (noEncoding e), s)) ∧ (¬(known e = true ∧ ¬isStr e = true) → (known e = true →
  OnSome (rawOf v) (fun t => ∀ c, CodecOf e c → BytesAs t c w s y) ((known v = true → y = (.error (typeX (cs "decoding to str: need a bytes-like object, " ++ (kindOf v ++ cs " found"))), s)) ∧ (¬known v = true → y = w.ask "str" [v, e] s))) ∧ (¬known e = true → y = w.ask "str" [v, e] s))
theorem strOf_iff {v e w s y} : StrOf v e w s y ↔ y = strOf v e w s := by
  unfold strOf; simp only [ite_run]; exact if_iff Iff.rfl (if_iff (onSome_iff (fun _ => by simp only [codecOf_iff, forall_eq]; exact bytesAs_iff) (by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl)) Iff.rfl)
/-- characters and ignorableWhitespace (:209-221): what is written is made of the text by f. -/
def chars (f : V → M V) (content : V) : M V := ifV content (do
  let _ ← call "self._finish_pending_start_element"
  let c ← isA (isStr content) content (cls "str") (return content) (do let e ← gen "_encoding"; strOf content e)
  writeX (f c)) (return .none)
def CharsAt (F : V → S → R V → Prop) (content : V) (w : World) (s : S) (y : R V) : Prop := IfV content w s y (fun s => On (w.ask "self._finish_pending_start_element" [] s) y fun _ s =>
  Got (fun z => IsA (isStr content) content (cls "str") w s z (fun s => z = (.ok content, s)) fun s => Gen s "_encoding" z fun e => StrOf content e w s z) y fun c s => WriteX (F c) w s y) fun s => y = (.ok .none, s)
theorem chars_iff {F f c w s y} (h : ∀ c s z, F c s z ↔ z = f c w s) : CharsAt F c w s y ↔ y = chars f c w s := ifV_iff (fun _ => by
  simp only [bind_run]; exact on_iff fun _ _ => got_iff (fun _ => isA_iff (fun _ => Iff.rfl) fun _ => by rw [bind_run]; exact gen_iff fun _ => strOf_iff) fun _ _ => writeX_iff (h _)) fun _ => Iff.rfl
def characters : V → M V := chars (escapeE 0 (dictV []))
def CharactersAt (c : V) (w : World) (s : S) (y : R V) : Prop := CharsAt (fun c s z => EscapeEAt 0 (dictV []) c w s z) c w s y
theorem characters_iff {c w s y} : CharactersAt c w s y ↔ y = characters c w s := chars_iff fun _ _ _ => escapeE_iff
def whitespace : V → M V := chars fun c => return c
def WhitespaceAt (c : V) (w : World) (s : S) (y : R V) : Prop := CharsAt (fun c s z => z = (.ok c, s)) c w s y
theorem whitespace_iff {c w s y} : WhitespaceAt c w s y ↔ y = whitespace c w s := chars_iff fun _ _ _ => Iff.rfl
def instruction (target data : V) : M V := do
  let _ ← call "self._finish_pending_start_element"
  writeX (do let a ← strN target; let b ← strN data; return .str (cs "<?" ++ (a ++ (cs " " ++ (b ++ cs "?>")))))
def InstructionAt (target data : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._finish_pending_start_element" [] s) y fun _ s => WriteX (fun s z => StrN target w s z fun a s => StrN data w s z fun b s => z = (.ok (.str (cs "<?" ++ (a ++ (cs " " ++ (b ++ cs "?>"))))), s)) w s y
theorem instruction_iff {t d w s y} : InstructionAt t d w s y ↔ y = instruction t d w s := by
  unfold instruction; rw [bind_run]; exact on_iff fun _ _ => writeX_iff fun _ _ => by simp only [bind_run]; exact strN_iff fun _ _ => strN_iff fun _ _ => Iff.rfl

/-! ### prepare_input_source -/
/-- `hasattr(v, n)`; what is no object has no read and no name. -/
def hasM (v : V) (n : String) (a b : M V) : M V := if known v = true then b else do let h ← call "hasattr" [v, st n]; ifV h a b
def HasM (v : V) (n : String) (w : World) (s : S) (y : R V) (A B : S → Prop) : Prop := (known v = true → B s) ∧ (¬known v = true → On (w.ask "hasattr" [v, st n] s) y fun h s => IfV h w s y A B)
theorem hasM_iff {v n w s y} {A B : S → Prop} {a b : M V} (h1 : ∀ s, A s ↔ y = a w s) (h2 : ∀ s, B s ↔ y = b w s) : HasM v n w s y A B ↔ y = hasM v n a b w s := by
  unfold hasM; rw [ite_run]; exact if_iff (h2 _) (by rw [bind_run]; exact on_iff fun _ _ => ifV_iff h1 h2)
def ofFile (f : V) : M V := do
  let src ← call "xmlreader.InputSource"
  let r ← method "read" f [.int 0]
  let _ ← isA (isStr r) r (cls "str") (method "setCharacterStream" src [f]) (method "setByteStream" src [f])
  let _ ← hasM f "name" (do
    let n ← method ".name" f []
    isA (isStr n) n (cls "str") (do let g ← method ".setSystemId" src []; let n ← method ".name" f []; callK g [n] []) (return .none)) (return .none)
  return src
def OfFile (f : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "xmlreader.InputSource" [] s) y fun src s => Got (Method "read" f [.int 0] [] w s) y fun r s =>
  Got (fun z => IsA (isStr r) r (cls "str") w s z (Method "setCharacterStream" src [f] [] w · z) (Method "setByteStream" src [f] [] w · z)) y fun _ s =>
  Got (fun z => HasM f "name" w s z (fun s => Got (Method ".name" f [] [] w s) z fun n s => IsA (isStr n) n (cls "str") w s z (fun s => Got (Method ".setSystemId" src [] [] w s) z fun g s => Got (Method ".name" f [] [] w s) z fun n s => CallK g [n] [] w s z) fun s => z = (.ok .none, s)) fun s => z = (.ok .none, s)) y fun _ s =>
  y = (.ok src, s)
theorem ofFile_iff {f w s y} : OfFile f w s y ↔ y = ofFile f w s := by
  unfold ofFile; simp only [bind_run]
  exact on_iff fun _ _ => got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => isA_iff (fun _ => method_iff) fun _ => method_iff) fun _ _ => got_iff (fun _ => hasM_iff (fun _ => by
    rw [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => isA_iff (fun _ => by simp only [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => method_iff) fun _ _ => callK_iff) fun _ => Iff.rfl) fun _ => Iff.rfl) fun _ _ => Iff.rfl
/-- The source has no stream yet: the system id is a file beside base, or else a URL that is joined to base. -/
def opened (src base : V) : M V := do
  let sysid ← method "getSystemId" src []
  let a ← call "os.path.normpath" [base]
  let head ← call "os.path.dirname" [a]
  let file ← call "os.path.join" [head, sysid]
  let b ← call "os.path.isfile" [file]
  let f ← ifV b (do let _ ← method "setSystemId" src [file]; call "open" [file, st "rb"]) (do
    let g ← method ".setSystemId" src []
    let u ← call "urllib.parse.urljoin" [base, sysid]
    let _ ← callK g [u] []
    let u ← method "getSystemId" src []
    call "urllib.request.urlopen" [u])
  let _ ← method "setByteStream" src [f]
  return src
def Opened (src base : V) (w : World) (s : S) (y : R V) : Prop := Got (Method "getSystemId" src [] [] w s) y fun sysid s => On (w.ask "os.path.normpath" [base] s) y fun a s => On (w.ask "os.path.dirname" [a] s) y fun head s => On (w.ask "os.path.join" [head, sysid] s) y fun file s => On (w.ask "os.path.isfile" [file] s) y fun b s =>
  Got (fun z => IfV b w s z (fun s => Got (Method "setSystemId" src [file] [] w s) z fun _ s => z = w.ask "open" [file, st "rb"] s) fun s =>
    Got (Method ".setSystemId" src [] [] w s) z fun g s => On (w.ask "urllib.parse.urljoin" [base, sysid] s) z fun u s => Got (CallK g [u] [] w s) z fun _ s => Got (Method "getSystemId" src [] [] w s) z fun u s => z = w.ask "urllib.request.urlopen" [u] s) y fun f s =>
  Got (Method "setByteStream" src [f] [] w s) y fun _ s => y = (.ok src, s)
theorem opened_iff {x b w s y} : Opened x b w s y ↔ y = opened x b w s := by
  unfold opened; simp only [bind_run]
  exact got_iff (fun _ => method_iff) fun _ _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => got_iff (fun _ => ifV_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => Iff.rfl) fun _ => by
    simp only [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => on_iff fun _ _ => got_iff (fun _ => callK_iff) fun _ _ => got_iff (fun _ => method_iff) fun _ _ => Iff.rfl) fun _ _ => got_iff (fun _ => method_iff) fun _ _ => Iff.rfl
def prepare (source base : V) : M V := do
  let source ← isA false source (cls "PathLike") (call "os.fspath" [source]) (return source)
  let src ← isA (isStr source) source (cls "str") (call "xmlreader.InputSource" [source]) (hasM source "read" (ofFile source) (return source))
  let a ← method "getCharacterStream" src []
  if a = .none then do
    let b ← method "getByteStream" src []
    if b = .none then opened src base else return src
  else return src
def PrepareAt (source base : V) (w : World) (s : S) (y : R V) : Prop := Got (fun z => IsA false source (cls "PathLike") w s z (fun s => z = w.ask "os.fspath" [source] s) fun s => z = (.ok source, s)) y fun source s =>
  Got (fun z => IsA (isStr source) source (cls "str") w s z (fun s => z = w.ask "xmlreader.InputSource" [source] s) fun s => HasM source "read" w s z (OfFile source w · z) fun s => z = (.ok source, s)) y fun src s =>
  Got (Method "getCharacterStream" src [] [] w s) y fun a s => (a = .none → Got (Method "getByteStream" src [] [] w s) y fun b s => (b = .none → Opened src base w s y) ∧ (¬b = .none → y = (.ok src, s))) ∧ (¬a = .none → y = (.ok src, s))
theorem prepare_iff {x b w s y} : PrepareAt x b w s y ↔ y = prepare x b w s := by
  unfold prepare; simp only [bind_run]
  exact got_iff (fun _ => isA_iff (fun _ => Iff.rfl) fun _ => Iff.rfl) fun _ _ => got_iff (fun _ => isA_iff (fun _ => Iff.rfl) fun _ => hasM_iff (fun _ => ofFile_iff) fun _ => Iff.rfl) fun _ _ => got_iff (fun _ => method_iff) fun _ _ => by
    rw [ite_run]; exact if_iff (by rw [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => by rw [ite_run]; exact if_iff opened_iff Iff.rfl) Iff.rfl
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx
