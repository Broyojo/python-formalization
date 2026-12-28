import PyLean.TextLibs.Dom.Builder

/-! `xml.dom.pulldom.PullDOM` and `SAX2DOM` (Lib/xml/dom/pulldom.py). The documents, nodes and parsers are other objects: a call of one may give any value or raise, and its answer may depend on all calls before it. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Dom.Pull

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Dom PyLean.TextLibs.Dom.Bld

/-- What the bodies do outside of their own object: `o.name(args)`, `o.name`, `o.name = v`, and the call of a function -/
inductive Call | meth (o : V) (name : String) (args : List V) | get (o : V) (name : String) | put (o : V) (name : String) (v : V) | fn (name : String) (args : List V)
  deriving DecidableEq
abbrev Log := List Call
/-- The answer to a call, given the calls before it -/
abbrev World := Log → Call → Except E V
/-- A body: from the attributes of its own object and the calls so far, the outcome, the attributes and the calls -/
def M (σ α : Type) := σ → Log → Except E α × σ × Log
def bndM (f : M σ α) (g : α → M σ β) : M σ β := fun p l => match f p l with | (.ok a, p, l) => g a p l | (.error e, p, l) => (.error e, p, l)
instance : Monad (M σ) where
  pure a := fun p l => (.ok a, p, l)
  bind := bndM
def raise (e : E) : M σ α := fun p l => (.error e, p, l)
def call (w : World) (c : Call) : M σ V := fun p l => (w l c, p, l ++ [c])
def self : M σ σ := fun p l => (.ok p, p, l)
def upd (h : σ → σ) : M σ Unit := fun p l => (.ok (), h p, l)
def lift (r : Except E α) : M σ α := fun p l => (r, p, l)

/-- What comes of the script S (calls, each with an answer and with the attributes that the object has when the call is made) and its end z, if the calls before are l: when a call of S raises, its exception, those attributes, and no further call; when each gives the answer of S, the end z. For other answers another script speaks. -/
def play (w : World) : List (Call × V × σ) → Except E α × σ → Log → Option (Except E α × σ × Log)
  | [], z, l => some (z.1, z.2, l)
  | (c, v, s) :: S, z, l => match w l c with
    | .error e => some (.error e, s, l ++ [c])
    | .ok v' => if v' = v then play w S z (l ++ [c]) else none
/-- From the attributes p the body f does what the script S says, and ends with r and the attributes p'. -/
def Follows (w : World) (f : M σ α) (p : σ) (S : List (Call × V × σ)) (r : Except E α) (p' : σ) : Prop := ∀ l x, play w S (r, p') l = some x → f p l = x

theorem f_end {w : World} {f : M σ α} {p p' : σ} {r : Except E α} (h : ∀ l, f p l = (r, p', l)) : Follows w f p [] r p' := fun l x e => by
  rw [h l]; exact Option.some.inj e
theorem f_pure (w : World) (a : α) (p : σ) : Follows w (pure a : M σ α) p [] (.ok a) p := f_end fun _ => rfl
theorem f_raise (w : World) (e : E) (p : σ) : Follows w (raise e : M σ α) p [] (.error e) p := f_end fun _ => rfl
theorem f_call {w : World} {c : Call} {v : V} {g : V → M σ α} {p p' : σ} {S : List (Call × V × σ)} {r : Except E α} (h : Follows w (g v) p S r p') :
    Follows w (call w c >>= g) p ((c, v, p) :: S) r p' := fun l x e => by
  show bndM (call w c) g p l = x
  unfold bndM call
  unfold play at e
  cases hw : w l c with
  | error q => rw [hw] at e; exact Option.some.inj e
  | ok u =>
    rw [hw] at e; dsimp only at e ⊢
    by_cases hu : u = v
    · subst hu; rw [if_pos rfl] at e; exact h _ x e
    · rw [if_neg hu] at e; cases e
theorem f_last {w : World} {c : Call} {v : V} {p : σ} : Follows w (call w c) p [(c, v, p)] (.ok v) p := fun l x e => by
  have := f_call (c := c) (f_pure w v p) l x e
  have q : ∀ r : Except E V × σ × Log, bndM (fun _ _ => r) (fun v => (pure v : M σ V)) p l = r := fun r => by rcases r with ⟨_ | _, _, _⟩ <;> rfl
  rw [← this]; exact (q (call w c p l)).symm
theorem f_self {w : World} {g : σ → M σ α} {p p' : σ} {S : List (Call × V × σ)} {r : Except E α} (h : Follows w (g p) p S r p') : Follows w (self >>= g) p S r p' := fun l x e => h l x e
theorem f_upd {w : World} {q : σ → σ} {g : Unit → M σ α} {p p' : σ} {S : List (Call × V × σ)} {r : Except E α} (h : Follows w (g ()) (q p) S r p') : Follows w (upd q >>= g) p S r p' := fun l x e => h l x e
theorem play_append (w : World) (S T : List (Call × V × σ)) (a : α) (q : σ) (z : Except E β × σ) (l : Log) : play w (S ++ T) z l =
    match play w S ((.ok a : Except E α), q) l with | none => none | some (.error e, s, l') => some (.error e, s, l') | some (.ok _, _, l') => play w T z l' := by
  induction S generalizing l with
  | nil => rfl
  | cons c S ih =>
    obtain ⟨c, v, s⟩ := c
    simp only [List.cons_append, play]
    cases w l c with
    | error e => rfl
    | ok u =>
      dsimp only; by_cases h : u = v
      · rw [if_pos h, if_pos h]; exact ih _
      · rw [if_neg h, if_neg h]
theorem f_seq {w : World} {f : M σ α} {g : α → M σ β} {p q p' : σ} {S T : List (Call × V × σ)} {a : α} {r : Except E β} (hf : Follows w f p S (.ok a) q) (hg : Follows w (g a) q T r p') :
    Follows w (f >>= g) p (S ++ T) r p' := fun l x e => by
  have P : ∀ S : List (Call × V × σ), ∀ l b s l', play w S ((.ok a : Except E α), q) l = some (.ok b, s, l') → b = a ∧ s = q := by
    intro S; induction S with
    | nil => intro l b s l' e; have := Option.some.inj e; simp only [Prod.mk.injEq, Except.ok.injEq] at this; exact ⟨this.1.symm, this.2.1.symm⟩
    | cons c S ih =>
      obtain ⟨c, v, t⟩ := c; intro l b s l' e; unfold play at e
      cases h : w l c with
      | error _ => rw [h] at e; have := Option.some.inj e; simp at this
      | ok u => rw [h] at e; dsimp only at e; by_cases k : u = v
                · rw [if_pos k] at e; exact ih _ _ _ _ e
                · rw [if_neg k] at e; cases e
  show bndM f g p l = x
  rw [play_append w S T a q] at e
  cases h : play w S ((.ok a : Except E α), q) l with
  | none => rw [h] at e; cases e
  | some y =>
    rw [h] at e; unfold bndM; rw [hf l y h]
    obtain ⟨_ | b, s, l'⟩ := y
    · exact Option.some.inj e
    · obtain ⟨rfl, rfl⟩ := P S l b s l' h; exact hg _ x e
theorem f_fail {w : World} {f : M σ α} {g : α → M σ β} {p p' : σ} {S : List (Call × V × σ)} {e : E} (hf : Follows w f p S (.error e) p') : Follows w (f >>= g) p S (.error e) p' := fun l x h => by
  have P : ∀ S : List (Call × V × σ), ∀ l, play w S ((.error e : Except E β), p') l = some x → ∃ y, play w S ((.error e : Except E α), p') l = some y ∧ x.2 = y.2 ∧ ∃ q, y.1 = .error q ∧ x.1 = .error q := by
    intro S; induction S with
    | nil => intro l h; have := Option.some.inj h; subst this; exact ⟨_, rfl, rfl, _, rfl, rfl⟩
    | cons c S ih =>
      obtain ⟨c, v, t⟩ := c; intro l h; unfold play at h ⊢
      cases k : w l c with
      | error _ => rw [k] at h; have := Option.some.inj h; subst this; exact ⟨_, rfl, rfl, _, rfl, rfl⟩
      | ok u => rw [k] at h; dsimp only at h ⊢; by_cases j : u = v
                · rw [if_pos j] at h ⊢; exact ih _ h
                · rw [if_neg j] at h; cases h
  obtain ⟨y, a, b, q, c, d⟩ := P S l h
  show bndM f g p l = x
  unfold bndM; rw [hf l y a]
  obtain ⟨y1, y2, y3⟩ := y; obtain ⟨x1, x2, x3⟩ := x
  simp only at b c d; subst c; subst d; rw [← b]

/-! ### PullDOM -/
/-- `(token, node)`; a pending processing instruction has target and data, a pending comment its text -/
abbrev Ev := String × List V
/-- A dict from uris (None among them: the parser gives it for `xmlns=""`) to prefixes or None -/
abbrev Dict := Option T → Option (Option T)
def Dict.set (d : Dict) (k : Option T) (v : Option T) : Dict := fun x => if x = k then some v else d x
/-- The attributes of a PullDOM. The events are linked lists `[event, next]`: `q` are those that can be reached from `firstEvent`; `last` is the place of `lastEvent`, `some 0` for `firstEvent` itself, `some k` for the k-th of q, none for one that was read already; `lastEv` is the event in it. `ctxs` is `_ns_contexts` with the newest first, `cur` is `_current_context`; `shared`: cur is the oldest one of ctxs, the same dict. `xmlns` is `_xmlns_attrs`, none if there is no such attribute. `given` is the dict in the AttributesNSImpl that startElementNS gets. -/
structure PD where
  factory : V := .none
  document : V := .none
  locator : V := .none
  q : List Ev := []
  last : Option Nat := some 0
  lastEv : Option Ev := none
  stack : List V := []
  ctxs : List Dict := []
  cur : Dict := fun _ => none
  shared : Bool := true
  xmlns : Option (List (T × V)) := none
  pending : Option (List Ev) := some []
  given : List ((Option T × T) × V) := []
/-- `self.lastEvent[1] = [e, None]`: what came behind it is gone -/
def PD.link (p : PD) (e : Ev) : PD := match p.last with | some k => { p with q := p.q.take k ++ [e] } | none => p
/-- `self.lastEvent = self.lastEvent[1]` after it -/
def PD.emit (p : PD) (e : Ev) : PD := { p.link e with last := p.last.map (· + 1), lastEv := some e }
def PD.push (p : PD) (v : V) : PD := { p with stack := p.stack ++ [v] }
def xmlNS : T := cs "http://www.w3.org/XML/1998/namespace"
def xmlnsNS : T := cs "http://www.w3.org/2000/xmlns/"
def d0 : Dict := fun u => if u = some xmlNS then some (some (cs "xml")) else none
/-- `PullDOM(documentFactory)` -/
def pdInit (factory : V) : PD := { factory := factory, ctxs := [d0], cur := d0 }
/-- `self.pop()`, the pop of the list -/
def popM : M PD V := fun p l => match p.stack.getLast? with | some v => (.ok v, { p with stack := p.stack.dropLast }, l) | none => (.error (err "IndexError" "pop from empty list"), p, l)
/-- `PullDOM.pop(self)`, the method of the class -/
def popC : M PD V := fun p l => match p.stack.getLast? with | some v => (.ok v, { p with stack := p.stack.dropLast }, l) | none => (.error (err "IndexError" "list index out of range"), p, l)
def setLocator (v : V) : M PD V := do upd fun p => { p with locator := v }; return .none
/-- `prefix or None` -/
def orNone (t : Option T) : Option T := if t = some [] then none else t
def vo : Option T → V | some t => .str t | none => .none
def startPrefixMapping (pre uri : Option T) : M PD V := do
  upd fun p => if p.xmlns.isNone then { p with xmlns := some [] } else p
  upd fun p => { p with xmlns := p.xmlns.map (· ++ [((orNone pre).getD (cs "xmlns"), vo uri)]) }
  upd fun p => { p with ctxs := p.cur :: p.ctxs }
  upd fun p => let c := p.cur.set uri (orNone pre); { p with cur := c, ctxs := if p.shared then p.ctxs.dropLast ++ [c] else p.ctxs }
  return .none
def endPrefixMapping (_pre : Option T) : M PD V := fun p l => match p.ctxs with
  | c :: r => (.ok .none, { p with cur := c, ctxs := r, shared := false }, l)
  | [] => (.error (err "IndexError" "pop from empty list"), p, l)
def tyErr (t : String) : E := err "TypeError" t
/-- The loop over the pending events -/
def pendLoop (w : World) : List Ev → M PD Unit
  | [] => pure ()
  | e :: r => do
    let p ← self
    if e.1 = "PROCESSING_INSTRUCTION" then
      match e.2 with
      | [t, d] => do
        let n ← call w (.meth p.document "createProcessingInstruction" [t, d])
        upd fun p => p.emit ("PROCESSING_INSTRUCTION", [n])
        pendLoop w r
      | _ => raise (err "ValueError" "not enough values to unpack (expected 3, got 2)")
    else do
      let n ← call w (.meth p.document "createComment" e.2)
      upd fun p => p.emit ("COMMENT", [n])
      pendLoop w r
def buildDocument (w : World) (uri tag : Option T) : M PD V := do
  let p ← self
  let node ← call w (.meth p.factory "createDocument" [vo uri, vo tag, .none])
  upd fun p => { p with document := node }
  upd fun p => p.emit ("START_DOCUMENT", [node])
  upd fun p => p.push node
  let p ← self
  match p.pending with
  | none => raise (tyErr "'NoneType' object is not iterable")
  | some l => do
    pendLoop w l
    upd fun p => { p with pending := none }
    call w (.get node "firstChild")
def attrLoop (w : World) (node : V) : List (T × V) → M PD Unit
  | [] => pure ()
  | (n, v) :: r => do
    let p ← self
    let a ← call w (.meth p.document "createAttribute" [.str n])
    let _ ← call w (.put a "value" v)
    let _ ← call w (.meth node "setAttributeNode" [a])
    attrLoop w node r
/-- The node of a start tag: made by the document, or as the first child of a new one -/
def nodeBy (w : World) (doc : V) (make : Call) (uri tag : Option T) : M PD V := if truth doc = true then call w make else buildDocument w uri tag
/-- The event of a start tag, and its node on the stack -/
def openTag (node : V) : M PD V := do
  upd fun p => p.emit ("START_ELEMENT", [node])
  upd fun p => p.push node
  return .none
def startElement (w : World) (name : T) (attrs : List (T × V)) : M PD V := do
  let p ← self
  let node ← nodeBy w p.document (.meth p.document "createElement" [.str name]) none (some name)
  attrLoop w node attrs
  openTag node
def endElement : M PD V := do
  let v ← popM
  upd fun p => p.emit ("END_ELEMENT", [v])
  return .none
def endElementNS : M PD V := do
  let v ← popM
  upd fun p => p.emit ("END_ELEMENT", [v])
  return .none
/-- `d[k] = v` -/
def dictSet (d : List ((Option T × T) × V)) (k : Option T × T) (v : V) : List ((Option T × T) × V) :=
  if d.any (·.1 = k) then d.map fun p => if p.1 = k then (k, v) else p else d ++ [(k, v)]
/-- `prefix + ":" + name if prefix else name` -/
def qual (pre : Option T) (n : T) : T := match pre with | some (c :: r) => (c :: r) ++ cs ":" ++ n | _ => n
/-- `self._current_context[uri]` -/
def ctx (uri : T) : M PD (Option T) := do
  let p ← self
  match p.cur (some uri) with | some x => return x | none => raise ⟨"KeyError", [.s uri]⟩
/-- `qname` for an attribute with the uri u (:90-102) -/
def attrName (u : T) (n : T) : M PD T := if u = xmlnsNS then pure (if n = cs "xmlns" then n else cs "xmlns:" ++ n) else do let x ← ctx u; return qual x n
def attrLoopNS (w : World) (node : V) : List ((Option T × T) × V) → M PD Unit
  | [] => pure ()
  | ((u, n), v) :: r =>
    if orNone u ≠ none then do
      let qn ← attrName (u.getD []) n
      let p ← self
      let a ← call w (.meth p.document "createAttributeNS" [vo u, .str qn])
      let _ ← call w (.meth node "setAttributeNodeNS" [a])
      let _ ← call w (.put a "value" v)
      attrLoopNS w node r
    else do
      let p ← self
      let a ← call w (.meth p.document "createAttribute" [.str n])
      let _ ← call w (.meth node "setAttributeNode" [a])
      let _ ← call w (.put a "value" v)
      attrLoopNS w node r
/-- The namespace declarations go into the attributes. -/
def mergeXmlns : M PD Unit := do
  let p ← self
  match p.xmlns with
  | some l => do
    upd fun p => { p with given := l.foldl (fun d x => dictSet d (some xmlnsNS, x.1) x.2) p.given }
    upd fun p => { p with xmlns := some [] }
  | none => pure ()
/-- `tagName`, made from the context if it is None -/
def tagFor (uri n : T) : Option T → M PD T | some t => pure t | none => do let x ← ctx uri; return qual x n
def nodeNS (w : World) (uri : Option T) (localname : T) (tagName : Option T) : M PD V :=
  if orNone uri ≠ none then do
    let tag ← tagFor (uri.getD []) localname tagName
    let p ← self
    nodeBy w p.document (.meth p.document "createElementNS" [vo uri, .str tag]) uri (some tag)
  else do
    let p ← self
    nodeBy w p.document (.meth p.document "createElement" [.str localname]) none (some localname)
/-- `startElementNS((uri, localname), tagName, attrs)` -/
def startElementNS (w : World) (uri : Option T) (localname : T) (tagName : Option T) : M PD V := do
  mergeXmlns
  let node ← nodeNS w uri localname tagName
  let p ← self
  attrLoopNS w node p.given
  openTag node
/-- `self.pending_events.append(event)` -/
def pend (e : Ev) : M PD V := do
  let p ← self
  match p.pending with
  | none => raise (err "AttributeError" "'NoneType' object has no attribute 'append'")
  | some l => do upd fun p => { p with pending := some (l ++ [e]) }; return .none
def comment (w : World) (s : V) : M PD V := do
  let p ← self
  if truth p.document = true then do
    let n ← call w (.meth p.document "createComment" [s])
    upd fun p => p.emit ("COMMENT", [n])
    return .none
  else pend ("COMMENT", [s])
def procInst (w : World) (target data : V) : M PD V := do
  let p ← self
  if truth p.document = true then do
    let n ← call w (.meth p.document "createProcessingInstruction" [target, data])
    upd fun p => p.emit ("PROCESSING_INSTRUCTION", [n])
    return .none
  else pend ("PROCESSING_INSTRUCTION", [target, data])
/-- `characters` and `ignorableWhitespace`, by the token -/
def textNode (w : World) (token : String) (chars : V) : M PD V := do
  let p ← self
  let n ← call w (.meth p.document "createTextNode" [chars])
  upd fun p => p.emit (token, [n])
  return .none
def characters (w : World) := textNode w "CHARACTERS"
def ignorableWhitespace (w : World) := textNode w "IGNORABLE_WHITESPACE"
/-- `startDocument()`; the read of `xml.dom.minidom.Document.implementation` is a call -/
def startDocument (w : World) : M PD V := do
  let p ← self
  if p.factory = .none then do
    let i ← call w (.fn "implementation" [])
    upd fun p => { p with factory := i }
    return .none
  else return .none
/-- `lastEvent` stays where it is. -/
def endDocument : M PD V := do
  upd fun p => p.link ("END_DOCUMENT", [p.document])
  let _ ← popM
  return .none
def clear : M PD V := do upd fun p => { p with document := .none }; return .none

/-! ### SAX2DOM -/
def idx (e : E) : Option V → M PD V | some v => pure v | none => raise e
def outOfRange : E := err "IndexError" "list index out of range"
/-- `parentNode.appendChild(curNode)` for `elementStack[-1]` and `elementStack[-2]` -/
def addTop (w : World) : M PD V := do
  let p ← self
  let cur ← idx outOfRange p.stack.reverse[0]?
  let par ← idx outOfRange p.stack.reverse[1]?
  let _ ← call w (.meth par "appendChild" [cur])
  return .none
/-- `self.lastEvent[0][1]` is added to `elementStack[-1]` -/
def addLast (w : World) : M PD V := do
  let p ← self
  match p.lastEv with
  | none => raise (tyErr "'NoneType' object is not subscriptable")
  | some e => do
    let node ← idx (err "IndexError" "tuple index out of range") e.2.head?
    let par ← idx outOfRange p.stack.getLast?
    let _ ← call w (.meth par "appendChild" [node])
    return .none
def sStartElement (w : World) (name : T) (attrs : List (T × V)) : M PD V := do let _ ← startElement w name attrs; addTop w
def sStartElementNS (w : World) (uri : Option T) (localname : T) (tagName : Option T) : M PD V := do let _ ← startElementNS w uri localname tagName; addTop w
def sProcInst (w : World) (target data : V) : M PD V := do let _ ← procInst w target data; addLast w
def sCharacters (w : World) (chars : V) : M PD V := do let _ ← characters w chars; addLast w
def sIgnorable (w : World) (chars : V) : M PD V := do let _ ← ignorableWhitespace w chars; addLast w

/-! ### ErrorHandler; `raised` is the exception given, none for an object that is none -/
def ehWarning (w : World) (x : V) : M Unit V := do let _ ← call w (.fn "print" [x]); return .none
def ehError (raised : Option E) : Except E V := .error (match raised with | some e => e | none => tyErr "exceptions must derive from BaseException")
def ehFatal := ehError
end PyLean.TextLibs.Dom.Pull
