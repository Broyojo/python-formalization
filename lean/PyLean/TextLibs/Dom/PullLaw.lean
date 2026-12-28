import PyLean.TextLibs.Dom.Pull

/-! What pins the handlers of PullDOM and SAX2DOM -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Dom.Pull

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Dom PyLean.TextLibs.Dom.Bld

/-- A script: calls, each with its answer and with the attributes of the handler when it is made -/
abbrev Script := List (Call × V × PD)
/-- A pending event with what the document makes of it -/
inductive Pend | pi (target data node : V) | com (text node : V)
def Pend.ev : Pend → Ev | .pi t d _ => ("PROCESSING_INSTRUCTION", [t, d]) | .com t _ => ("COMMENT", [t])
def Pend.made : Pend → Ev | .pi _ _ n => ("PROCESSING_INSTRUCTION", [n]) | .com _ n => ("COMMENT", [n])
def Pend.step (d : V) : Pend → Call × V | .pi t e n => (.meth d "createProcessingInstruction" [t, e], n) | .com t n => (.meth d "createComment" [t], n)
/-- The pending events are made and put behind the others one by one. -/
def pendScript (d : V) : PD → List Pend → Script × PD
  | p, [] => ([], p)
  | p, e :: r => let s := pendScript d (p.emit e.made) r; ((e.step d).1, (e.step d).2, p) :: s.1 |> (·, s.2)
/-- The attributes after `createDocument` has given d, before the pending events -/
def withDoc (p : PD) (d : V) : PD := { p.emit ("START_DOCUMENT", [d]) with document := d, stack := p.stack ++ [d] }
/-- How the node of a start tag is made: by the document, or, without one, as the first child of a new document, for which START_DOCUMENT and the pending events are put in the queue -/
inductive Made (p : PD) (make : Call) (uri tag : Option T) : Script → V → PD → Prop
  | old (node : V) (h : truth p.document = true) : Made p make uri tag [(make, node, p)] node p
  | new (d node : V) (es : List Pend) (h : truth p.document = false) (hp : p.pending = some (es.map Pend.ev)) : Made p make uri tag
      ((.meth p.factory "createDocument" [vo uri, vo tag, .none], d, p) :: ((pendScript d (withDoc p d) es).1 ++
        [(.get d "firstChild", node, { (pendScript d (withDoc p d) es).2 with pending := none })])) node { (pendScript d (withDoc p d) es).2 with pending := none }
/-- An attribute without namespace: name, value, and the answers of three calls -/
structure At where
  name : T
  value : V
  node : V
  r1 : V
  r2 : V
def At.script (p : PD) (e : V) (a : At) : Script := [(.meth p.document "createAttribute" [.str a.name], a.node, p), (.put a.node "value" a.value, a.r1, p), (.meth e "setAttributeNode" [a.node], a.r2, p)]
/-- The start tag is put in the queue and on the stack -/
def opened (p : PD) (node : V) : PD := { p.emit ("START_ELEMENT", [node]) with stack := p.stack ++ [node] }
/-- The qualified name for the attribute n with the uri u: `xmlns` or `xmlns:n` for a declaration; else with the prefix that the context has for u, or without one -/
inductive QName (cur : Dict) : T → T → T → Prop
  | dflt : QName cur xmlnsNS (cs "xmlns") (cs "xmlns")
  | decl (n : T) (h : n ≠ cs "xmlns") : QName cur xmlnsNS n (cs "xmlns:" ++ n)
  | bare (u n : T) (h : u ≠ xmlnsNS) (hc : cur (some u) = some none ∨ cur (some u) = some (some [])) : QName cur u n n
  | pre (u n : T) (c : Nat) (r : T) (h : u ≠ xmlnsNS) (hc : cur (some u) = some (some (c :: r))) : QName cur u n (c :: r ++ cs ":" ++ n)
/-- The qualified name of an element: also a uri of the declarations is looked for in the context -/
inductive EName (cur : Dict) (u n : T) : T → Prop
  | bare (hc : cur (some u) = some none ∨ cur (some u) = some (some [])) : EName cur u n n
  | pre (c : Nat) (r : T) (hc : cur (some u) = some (some (c :: r))) : EName cur u n (c :: r ++ cs ":" ++ n)
/-- An attribute with or without namespace, the name that the document gets for it, and the answers -/
structure AtN where
  uri : Option T
  name : T
  value : V
  qname : T
  node : V
  r1 : V
  r2 : V
def NoUri (u : Option T) : Prop := u = none ∨ u = some []
def AtN.ok (cur : Dict) (a : AtN) : Prop := (NoUri a.uri ∧ a.qname = a.name) ∨ ∃ c r, a.uri = some (c :: r) ∧ QName cur (c :: r) a.name a.qname
def AtN.key (a : AtN) : (Option T × T) × V := ((a.uri, a.name), a.value)
def AtN.script (p : PD) (e : V) (a : AtN) : Script :=
  match a.uri with
  | some (c :: r) => [(.meth p.document "createAttributeNS" [.str (c :: r), .str a.qname], a.node, p), (.meth e "setAttributeNodeNS" [a.node], a.r1, p), (.put a.node "value" a.value, a.r2, p)]
  | _ => [(.meth p.document "createAttribute" [.str a.name], a.node, p), (.meth e "setAttributeNode" [a.node], a.r1, p), (.put a.node "value" a.value, a.r2, p)]
/-- The attributes with the namespace declarations that came before the tag, which are forgotten then -/
def merged (p : PD) : PD := match p.xmlns with | none => p | some l => { p with xmlns := some [], given := l.foldl (fun d x => dictSet d (some xmlnsNS, x.1) x.2) p.given }

structure Sax where
  start : World → T → List (T × V) → M PD V
  startNS : World → Option T → T → Option T → M PD V
  end_ : M PD V
  endNS : M PD V
  comment : World → V → M PD V
  pi : World → V → V → M PD V
  chars : World → V → M PD V
  white : World → V → M PD V
  startDoc : World → M PD V
  endDoc : M PD V
  build : World → Option T → Option T → M PD V
def pullDOM : Sax := ⟨startElement, startElementNS, endElement, endElementNS, comment, procInst, characters, ignorableWhitespace, startDocument, endDocument, buildDocument⟩

/-- `emit`: with lastEvent at the end of the queue, as it is but after endDocument and for an event read already, the new event comes last and lastEvent stands on it; before endDocument's event it takes its place; behind an event that was read already nothing can be reached. -/
def QueueLaw : Prop := ∀ (p : PD) (e : Ev),
  (p.last = some p.q.length → p.emit e = { p with q := p.q ++ [e], last := some (p.q ++ [e]).length, lastEv := some e } ∧ p.link e = { p with q := p.q ++ [e] }) ∧
  (∀ q x, p.q = q ++ [x] → p.last = some q.length → p.emit e = { p with q := q ++ [e], last := some (q ++ [e]).length, lastEv := some e }) ∧
  (p.last = none → p.emit e = { p with lastEv := some e } ∧ p.link e = p)
theorem queueLaw_proven : QueueLaw := by
  intro p e
  refine ⟨fun h => ?_, fun q x hq h => ?_, fun h => ?_⟩
  · unfold PD.emit PD.link; rw [h]; simp
  · unfold PD.emit PD.link; rw [h]; simp [hq]
  · unfold PD.emit PD.link; rw [h]; simp [h]
def StartLaw (f : Sax) : Prop := ∀ (w : World) (p : PD),
  (∀ name (as : List At) S node p', Made p (.meth p.document "createElement" [.str name]) none (some name) S node p' →
    Follows w (f.start w name (as.map fun a => (a.name, a.value))) p (S ++ as.flatMap (At.script p' node)) (.ok .none) (opened p' node)) ∧
  (∀ uri tag make S node p', Made p make uri tag S node p' → truth p.document = false → Follows w (f.build w uri tag) p S (.ok node) p') ∧
  (∀ uri tag d, p.pending = none → Follows w (f.build w uri tag) p [(.meth p.factory "createDocument" [vo uri, vo tag, .none], d, p)] (.error (tyErr "'NoneType' object is not iterable")) (withDoc p d)) ∧
  (∀ name attrs d, truth p.document = false → p.pending = none → Follows w (f.start w name attrs) p [(.meth p.factory "createDocument" [.none, .str name, .none], d, p)] (.error (tyErr "'NoneType' object is not iterable")) (withDoc p d))
/-- The element of a start tag with namespaces: which call makes it, or a uri that the context does not know -/
inductive Tag (cur : Dict) (uri : Option T) (n : T) (tagName : Option T) (doc : V) : Call → Option T → T → Prop
  | plain (h : NoUri uri) : Tag cur uri n tagName doc (.meth doc "createElement" [.str n]) none n
  | given (c : Nat) (r t : T) (h : uri = some (c :: r)) (ht : tagName = some t) : Tag cur uri n tagName doc (.meth doc "createElementNS" [.str (c :: r), .str t]) uri t
  | made (c : Nat) (r t : T) (h : uri = some (c :: r)) (ht : tagName = none) (hq : EName cur (c :: r) n t) : Tag cur uri n tagName doc (.meth doc "createElementNS" [.str (c :: r), .str t]) uri t
def StartNSLaw (f : Sax) : Prop := ∀ (w : World) (p : PD) (uri : Option T) (n : T) (tagName : Option T),
  (∀ c r, uri = some (c :: r) → tagName = none → p.cur (some (c :: r)) = none → Follows w (f.startNS w uri n tagName) p [] (.error ⟨"KeyError", [.s (c :: r)]⟩) (merged p)) ∧
  (∀ make u t d, Tag p.cur uri n tagName p.document make u t → truth p.document = false → p.pending = none →
    Follows w (f.startNS w uri n tagName) p [(.meth p.factory "createDocument" [vo u, .str t, .none], d, merged p)] (.error (tyErr "'NoneType' object is not iterable")) (withDoc (merged p) d)) ∧
  ∀ make u t S node p', Tag p.cur uri n tagName p.document make u t → Made (merged p) make u (some t) S node p' → ∀ as : List AtN, (∀ a ∈ as, a.ok p.cur) →
    ((merged p).given = as.map AtN.key → Follows w (f.startNS w uri n tagName) p (S ++ as.flatMap (AtN.script p' node)) (.ok .none) (opened p' node)) ∧
    ∀ c r m v rest, p.cur (some (c :: r)) = none → c :: r ≠ xmlnsNS → (merged p).given = as.map AtN.key ++ ((some (c :: r), m), v) :: rest →
      Follows w (f.startNS w uri n tagName) p (S ++ as.flatMap (AtN.script p' node)) (.error ⟨"KeyError", [.s (c :: r)]⟩) p'
/-- Every start tag and every attribute has a reading: a name, or a uri that is not in the context. -/
def Readings : Prop := ∀ (cur : Dict) (u : T) (n : T), (cur (some u) = none ∨ ∃ t, EName cur u n t) ∧ (u ≠ xmlnsNS ∧ cur (some u) = none ∨ ∃ t, QName cur u n t)
theorem readings_proven : Readings := by
  intro cur u n
  constructor
  · rcases h : cur (some u) with _ | _ | _ | ⟨c, r⟩
    · exact .inl rfl
    · exact .inr ⟨_, .bare (.inl h)⟩
    · exact .inr ⟨_, .bare (.inr h)⟩
    · exact .inr ⟨_, .pre c r h⟩
  · by_cases x : u = xmlnsNS
    · subst x
      by_cases y : n = cs "xmlns"
      · subst y; exact .inr ⟨_, .dflt⟩
      · exact .inr ⟨_, .decl n y⟩
    · rcases h : cur (some u) with _ | _ | _ | ⟨c, r⟩
      · exact .inl ⟨x, rfl⟩
      · exact .inr ⟨_, .bare u n x (.inl h)⟩
      · exact .inr ⟨_, .bare u n x (.inr h)⟩
      · exact .inr ⟨_, .pre u n c r x h⟩
def EventLaw (f : Sax) : Prop := ∀ (w : World) (p : PD),
  (∀ s v, p.stack = s ++ [v] → Follows w f.end_ p [] (.ok .none) { p.emit ("END_ELEMENT", [v]) with stack := s } ∧ Follows w f.endNS p [] (.ok .none) { p.emit ("END_ELEMENT", [v]) with stack := s }) ∧
  (p.stack = [] → Follows w f.end_ p [] (.error (err "IndexError" "pop from empty list")) p ∧ Follows w f.endNS p [] (.error (err "IndexError" "pop from empty list")) p) ∧
  (truth p.document = true → (∀ s n, Follows w (f.comment w s) p [(.meth p.document "createComment" [s], n, p)] (.ok .none) (p.emit ("COMMENT", [n]))) ∧
    ∀ t d n, Follows w (f.pi w t d) p [(.meth p.document "createProcessingInstruction" [t, d], n, p)] (.ok .none) (p.emit ("PROCESSING_INSTRUCTION", [n]))) ∧
  (truth p.document = false → (∀ l, p.pending = some l → (∀ s, Follows w (f.comment w s) p [] (.ok .none) { p with pending := some (l ++ [("COMMENT", [s])]) }) ∧
      ∀ t d, Follows w (f.pi w t d) p [] (.ok .none) { p with pending := some (l ++ [("PROCESSING_INSTRUCTION", [t, d])]) }) ∧
    (p.pending = none → (∀ s, Follows w (f.comment w s) p [] (.error (err "AttributeError" "'NoneType' object has no attribute 'append'")) p) ∧
      ∀ t d, Follows w (f.pi w t d) p [] (.error (err "AttributeError" "'NoneType' object has no attribute 'append'")) p)) ∧
  (∀ s n, Follows w (f.chars w s) p [(.meth p.document "createTextNode" [s], n, p)] (.ok .none) (p.emit ("CHARACTERS", [n])) ∧
    Follows w (f.white w s) p [(.meth p.document "createTextNode" [s], n, p)] (.ok .none) (p.emit ("IGNORABLE_WHITESPACE", [n]))) ∧
  (∀ i, p.factory = .none → Follows w (f.startDoc w) p [(.fn "implementation" [], i, p)] (.ok .none) { p with factory := i }) ∧ (p.factory ≠ .none → Follows w (f.startDoc w) p [] (.ok .none) p) ∧
  (∀ s v, p.stack = s ++ [v] → Follows w f.endDoc p [] (.ok .none) { p.link ("END_DOCUMENT", [p.document]) with stack := s }) ∧
  (p.stack = [] → Follows w f.endDoc p [] (.error (err "IndexError" "pop from empty list")) (p.link ("END_DOCUMENT", [p.document])))

/-! ### Proofs -/
theorem pend_follows (w : World) : ∀ (es : List Pend) (p : PD), Follows w (pendLoop w (es.map Pend.ev)) p (pendScript p.document p es).1 (.ok ()) (pendScript p.document p es).2 := by
  intro es; induction es with
  | nil => intro p; exact f_pure w () p
  | cons e r ih =>
    intro p
    have hd : (p.emit e.made).document = p.document := by unfold PD.emit PD.link; cases p.last <;> rfl
    have := ih (p.emit e.made); rw [hd] at this
    cases e with
    | pi t d n =>
      unfold pendLoop pendScript List.map; dsimp only [Pend.ev]
      refine f_self ?_; rw [if_pos rfl]; exact f_call (f_upd this)
    | com t n =>
      unfold pendLoop pendScript List.map; dsimp only [Pend.ev]
      refine f_self ?_; rw [if_neg (by decide)]; exact f_call (f_upd this)
theorem emit_doc (p : PD) (d : V) (e : Ev) : ({ p with document := d } : PD).emit e = { p.emit e with document := d } := by unfold PD.emit PD.link; cases p.last <;> rfl
theorem emit_fields (p : PD) (e : Ev) : (p.emit e).stack = p.stack ∧ (p.emit e).pending = p.pending ∧ (p.emit e).cur = p.cur ∧ (p.emit e).given = p.given ∧ (p.emit e).document = p.document := by
  unfold PD.emit PD.link; cases p.last <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem withDoc_eq (p : PD) (d : V) : (({ p with document := d } : PD).emit ("START_DOCUMENT", [d])).push d = withDoc p d := by
  rw [emit_doc]; unfold PD.push withDoc; dsimp only; rw [(emit_fields p _).1]
theorem withDoc_pending (p : PD) (d : V) : (withDoc p d).pending = p.pending := (emit_fields p ("START_DOCUMENT", [d])).2.1
theorem build_follows (w : World) (p : PD) (uri tag : Option T) (d node : V) (es : List Pend) (hp : p.pending = some (es.map Pend.ev)) :
    Follows w (buildDocument w uri tag) p ((.meth p.factory "createDocument" [vo uri, vo tag, .none], d, p) :: ((pendScript d (withDoc p d) es).1 ++
        [(.get d "firstChild", node, { (pendScript d (withDoc p d) es).2 with pending := none })])) (.ok node) { (pendScript d (withDoc p d) es).2 with pending := none } := by
  unfold buildDocument
  refine f_self (f_call (f_upd (f_upd (f_upd ?_))))
  rw [withDoc_eq]
  refine f_self ?_
  rw [withDoc_pending, hp]; dsimp only
  exact f_seq (pend_follows w es (withDoc p d)) (f_upd f_last)
theorem build_none (w : World) (p : PD) (uri tag : Option T) (d : V) (hp : p.pending = none) :
    Follows w (buildDocument w uri tag) p [(.meth p.factory "createDocument" [vo uri, vo tag, .none], d, p)] (.error (tyErr "'NoneType' object is not iterable")) (withDoc p d) := by
  unfold buildDocument
  refine f_self (f_call (f_upd (f_upd (f_upd ?_))))
  rw [withDoc_eq]
  refine f_self ?_
  rw [withDoc_pending, hp]; exact f_raise w _ _
theorem made_follows {w : World} {p p' : PD} {make : Call} {uri tag : Option T} {S : Script} {node : V} (m : Made p make uri tag S node p') :
    Follows w (nodeBy w p.document make uri tag) p S (.ok node) p' := by
  unfold nodeBy
  cases m with
  | old _ h => rw [if_pos h]; exact f_last
  | new d _ es h hp => rw [if_neg (by rw [h]; decide)]; exact build_follows w p uri tag d node es hp
theorem attr_follows (w : World) (p : PD) (e : V) : ∀ as : List At, Follows w (attrLoop w e (as.map fun a => (a.name, a.value))) p (as.flatMap (At.script p e)) (.ok ()) p := by
  intro as; induction as with
  | nil => exact f_pure w () p
  | cons a r ih => exact f_self (f_call (f_call (f_call ih)))
theorem opened_eq (p : PD) (n : V) : (p.emit ("START_ELEMENT", [n])).push n = opened p n := by unfold PD.push opened; rw [(emit_fields p _).1]
theorem open_follows (w : World) (p : PD) (n : V) : Follows w (openTag n) p [] (.ok .none) (opened p n) := by
  rw [← opened_eq]; exact f_upd (f_upd (f_pure w _ _))
theorem startLaw_proven : StartLaw pullDOM := by
  intro w p
  refine ⟨fun name as S node p' m => ?_, fun uri tag make S node p' m h => ?_, fun uri tag d h => build_none w p uri tag d h, fun name attrs d h hp => ?_⟩
  · show Follows w (startElement w name _) p _ _ _
    unfold startElement
    refine f_self (f_seq (made_follows m) ?_)
    have := f_seq (g := fun _ => openTag node) (attr_follows w p' node as) (open_follows w p' node)
    rw [List.append_nil] at this; exact this
  · have := made_follows (w := w) m; unfold nodeBy at this; rwa [if_neg (by rw [h]; decide)] at this
  · show Follows w (startElement w name _) p _ _ _
    unfold startElement
    refine f_self (f_fail ?_)
    unfold nodeBy; rw [if_neg (by rw [h]; decide)]
    exact (build_none w p none (some name) d hp)

theorem orNone_some {c : Nat} {r : T} : orNone (some (c :: r)) = some (c :: r) := by unfold orNone; rw [if_neg (by simp)]
theorem orNone_no {u : Option T} (h : NoUri u) : orNone u = none := by rcases h with rfl | rfl <;> rfl
theorem ctx_ok {p : PD} {u : T} {x : Option T} (h : p.cur (some u) = some x) (l : Log) : ctx u p l = (.ok x, p, l) := by
  show (match p.cur (some u) with | some x => pure x | none => raise ⟨"KeyError", [.s u]⟩ : M PD (Option T)) p l = _; rw [h]; rfl
theorem ctx_no {p : PD} {u : T} (h : p.cur (some u) = none) (l : Log) : ctx u p l = (.error ⟨"KeyError", [.s u]⟩, p, l) := by
  show (match p.cur (some u) with | some x => pure x | none => raise ⟨"KeyError", [.s u]⟩ : M PD (Option T)) p l = _; rw [h]; rfl
theorem ctx_seq {w : World} {p : PD} {u t : T} {n : T} {x : Option T} (h : p.cur (some u) = some x) (ht : qual x n = t) : Follows w (do let x ← ctx u; return qual x n : M PD T) p [] (.ok t) p := f_end fun l => by
  show bndM (ctx u) _ p l = _; unfold bndM; rw [ctx_ok h, ← ht]; rfl
theorem ctx_none {w : World} {p : PD} {u : T} (h : p.cur (some u) = none) (g : Option T → M PD α) : Follows w (ctx u >>= g) p [] (.error ⟨"KeyError", [.s u]⟩) p := f_end fun l => by
  show bndM (ctx u) _ p l = _; unfold bndM; rw [ctx_no h]
theorem qname_follows {w : World} {p : PD} {u n t : T} (h : QName p.cur u n t) : Follows w (attrName u n) p [] (.ok t) p := by
  unfold attrName
  cases h with
  | dflt => rw [if_pos rfl, if_pos rfl]; exact f_pure w _ p
  | decl _ h => rw [if_pos rfl, if_neg h]; exact f_pure w _ p
  | bare _ _ h hc => rw [if_neg h]; rcases hc with hc | hc <;> exact ctx_seq hc rfl
  | pre _ _ c r h hc => rw [if_neg h]; exact ctx_seq hc rfl
theorem atNS_follows (w : World) (p : PD) (e : V) (z : Except E Unit) (rest : List ((Option T × T) × V)) (hz : Follows w (attrLoopNS w e rest) p [] z p) :
    ∀ as : List AtN, (∀ a ∈ as, a.ok p.cur) → Follows w (attrLoopNS w e (as.map AtN.key ++ rest)) p (as.flatMap (AtN.script p e)) z p := by
  intro as; induction as with
  | nil => intro _; exact hz
  | cons a r ih =>
    intro H
    have ih := ih fun a h => H a (.tail _ h)
    have ha := H a (.head _)
    obtain ⟨u, n, v, qn, x, r1, r2⟩ := a
    rcases ha with ⟨hu, hq⟩ | ⟨c, t, hu, hq⟩
    · dsimp only at hu hq
      have hs : (AtN.script p e ⟨u, n, v, qn, x, r1, r2⟩) = [(.meth p.document "createAttribute" [.str n], x, p), (.meth e "setAttributeNode" [x], r1, p), (.put x "value" v, r2, p)] := by rcases hu with rfl | rfl <;> rfl
      rw [List.flatMap_cons, hs]
      show Follows w (attrLoopNS w e (((u, n), v) :: (r.map AtN.key ++ rest))) _ _ _ _
      unfold attrLoopNS; rw [if_neg (by rw [orNone_no hu]; simp)]
      exact f_self (f_call (f_call (f_call ih)))
    · dsimp only at hu hq; subst hu
      show Follows w (attrLoopNS w e (((some (c :: t), n), v) :: (r.map AtN.key ++ rest))) _ _ _ _
      unfold attrLoopNS; rw [if_pos (by rw [orNone_some]; simp)]
      exact f_seq (S := []) (qname_follows hq) (f_self (f_call (f_call (f_call ih))))
theorem merged_cur (p : PD) : (merged p).cur = p.cur ∧ (merged p).document = p.document := by unfold merged; cases p.xmlns <;> exact ⟨rfl, rfl⟩
theorem pendScript_fields (d : V) : ∀ (es : List Pend) (p : PD), (pendScript d p es).2.cur = p.cur ∧ (pendScript d p es).2.given = p.given := by
  intro es; induction es with
  | nil => intro p; exact ⟨rfl, rfl⟩
  | cons e r ih => intro p; have := ih (p.emit e.made); rw [(emit_fields p _).2.2.1, (emit_fields p _).2.2.2.1] at this; exact this
theorem made_fields {p p' : PD} {make : Call} {uri tag : Option T} {S : Script} {node : V} (m : Made p make uri tag S node p') : p'.cur = p.cur ∧ p'.given = p.given := by
  cases m with
  | old _ h => exact ⟨rfl, rfl⟩
  | new d _ es h hp =>
    have := pendScript_fields d es (withDoc p d)
    exact ⟨this.1.trans (emit_fields p _).2.2.1, this.2.trans (emit_fields p _).2.2.2.1⟩
theorem merge_follows (w : World) (p : PD) : Follows w mergeXmlns p [] (.ok ()) (merged p) := f_end fun l => by
  unfold mergeXmlns merged
  show (match p.xmlns with | some l => _ | none => _ : M PD Unit) p l = _
  cases p.xmlns <;> rfl
/-- What `nodeNS` calls for a tag that has a reading -/
theorem tag_follows {w : World} {p p' : PD} {uri : Option T} {n : T} {tagName : Option T} {make : Call} {u : Option T} {t : T} {S : Script} {r : Except E V} (tg : Tag p.cur uri n tagName p.document make u t)
    (mf : Follows w (nodeBy w (merged p).document make u (some t)) (merged p) S r p') : Follows w (nodeNS w uri n tagName) (merged p) S r p' := by
  obtain ⟨mc, md⟩ := merged_cur p
  unfold nodeNS
  cases tg with
  | plain h => rw [if_neg (by rw [orNone_no h]; simp)]; refine f_self ?_; rw [← md] at mf; exact mf
  | given c r _ h ht =>
    subst h; subst ht; rw [if_pos (by rw [orNone_some]; simp)]
    refine f_seq (S := []) (f_pure w t _) (f_self ?_); rw [← md] at mf; exact mf
  | made c r _ h ht hq =>
    subst h; subst ht; rw [if_pos (by rw [orNone_some]; simp)]
    have q : Follows w (tagFor (c :: r) n none) (merged p) [] (.ok t) (merged p) := by
      cases hq with
      | bare hc => rcases hc with hc | hc <;> exact ctx_seq (by rw [mc]; exact hc) rfl
      | pre _ _ hc => exact ctx_seq (by rw [mc]; exact hc) rfl
    refine f_seq (S := []) q (f_self ?_); rw [← md] at mf; exact mf
theorem startNSLaw_proven : StartNSLaw pullDOM := by
  intro w p uri n tagName
  obtain ⟨mc, md⟩ := merged_cur p
  refine ⟨fun c r hu ht hc => ?_, fun make u t d tg hd hp => ?_, fun make u t S node p' tg m as ha => ?_⟩
  · subst hu; subst ht
    show Follows w (startElementNS w _ _ _) p _ _ _
    unfold startElementNS
    refine f_seq (S := []) (merge_follows w p) (f_fail ?_)
    unfold nodeNS; rw [if_pos (by rw [orNone_some]; simp)]
    exact f_fail (ctx_none (by rw [mc]; exact hc) _)
  · show Follows w (startElementNS w _ _ _) p _ _ _
    unfold startElementNS
    refine f_seq (S := []) (merge_follows w p) (f_fail (tag_follows tg ?_))
    unfold nodeBy; rw [if_neg (by rw [md, hd]; decide)]
    have mp : (merged p).pending = none := by unfold merged; cases p.xmlns <;> exact hp
    have mw : (merged p).factory = p.factory := by unfold merged; cases p.xmlns <;> rfl
    rw [← mw]; exact build_none w (merged p) u (some t) d mp
  · have head : Follows w (nodeNS w uri n tagName) (merged p) S (.ok node) p' := by
      have mf := made_follows (w := w) m
      exact tag_follows tg mf
    obtain ⟨mc', mg'⟩ := made_fields m
    have ha' : ∀ a ∈ as, a.ok p'.cur := by rw [mc', mc]; exact ha
    refine ⟨fun hg => ?_, fun c r m' v rest hc hx hg => ?_⟩
    · show Follows w (startElementNS w _ _ _) p _ _ _
      unfold startElementNS
      refine f_seq (S := []) (merge_follows w p) (f_seq head (f_self ?_))
      rw [mg', hg]
      have := f_seq (f := attrLoopNS w node (as.map AtN.key)) (a := ()) (g := fun _ => openTag node) (by simpa using atNS_follows w p' node (.ok ()) [] (f_pure w () p') as ha')
        (open_follows w p' node)
      rw [List.append_nil] at this; exact this
    · show Follows w (startElementNS w _ _ _) p _ _ _
      unfold startElementNS
      refine f_seq (S := []) (merge_follows w p) (f_seq head (f_self ?_))
      rw [mg', hg]
      refine f_fail (atNS_follows w p' node _ _ ?_ as ha')
      unfold attrLoopNS; rw [if_pos (by rw [orNone_some]; simp)]
      refine f_fail ?_; unfold attrName; rw [if_neg (show ¬ (some (c :: r)).getD [] = xmlnsNS from hx)]
      exact (ctx_none (by rw [mc', mc]; exact hc) _)
theorem pop_ok {w : World} {p : PD} {s : List V} {v : V} (h : p.stack = s ++ [v]) : Follows w popM p [] (.ok v) { p with stack := s } := f_end fun l => by
  unfold popM; rw [h]; simp
theorem pop_no {w : World} {p : PD} (h : p.stack = []) : Follows w popM p [] (.error (err "IndexError" "pop from empty list")) p := f_end fun l => by unfold popM; rw [h]; rfl
theorem emit_stack (p : PD) (s : List V) (e : Ev) : ({ p with stack := s } : PD).emit e = { p.emit e with stack := s } := by unfold PD.emit PD.link; cases p.last <;> rfl
theorem link_stack (p : PD) (e : Ev) : (p.link e).stack = p.stack := by unfold PD.link; cases p.last <;> rfl
theorem eventLaw_proven : EventLaw pullDOM := by
  intro w p
  have no : ∀ {b : Bool}, b = false → ¬ b = true := fun h => by rw [h]; decide
  refine ⟨fun s v h => ?_, fun h => ?_, fun h => ⟨fun s n => ?_, fun t d n => ?_⟩, fun h => ⟨fun l hl => ⟨fun s => ?_, fun t d => ?_⟩, fun hl => ⟨fun s => ?_, fun t d => ?_⟩⟩, fun s n => ⟨?_, ?_⟩, fun i h => ?_, fun h => ?_, fun s v h => ?_, fun h => ?_⟩
  · have := f_seq (S := []) (g := fun v => (do upd fun p => p.emit ("END_ELEMENT", [v]); return V.none : M PD V)) (pop_ok (w := w) h) (f_upd (f_pure w V.none _) : Follows w (do upd fun p => p.emit ("END_ELEMENT", [v]); return V.none : M PD V) _ _ _ _)
    rw [emit_stack] at this; exact ⟨this, this⟩
  · exact ⟨f_fail (pop_no h), f_fail (pop_no h)⟩
  · show Follows w (comment w s) p _ _ _; unfold comment; refine f_self ?_; rw [if_pos h]; exact f_call (f_upd (f_pure w _ _))
  · show Follows w (procInst w t d) p _ _ _; unfold procInst; refine f_self ?_; rw [if_pos h]; exact f_call (f_upd (f_pure w _ _))
  · show Follows w (comment w s) p _ _ _; unfold comment pend; refine f_self ?_; rw [if_neg (no h)]; refine f_self ?_; rw [hl]; exact f_upd (f_pure w _ _)
  · show Follows w (procInst w t d) p _ _ _; unfold procInst pend; refine f_self ?_; rw [if_neg (no h)]; refine f_self ?_; rw [hl]; exact f_upd (f_pure w _ _)
  · show Follows w (comment w s) p _ _ _; unfold comment pend; refine f_self ?_; rw [if_neg (no h)]; refine f_self ?_; rw [hl]; exact f_raise w _ _
  · show Follows w (procInst w t d) p _ _ _; unfold procInst pend; refine f_self ?_; rw [if_neg (no h)]; refine f_self ?_; rw [hl]; exact f_raise w _ _
  · exact f_self (f_call (f_upd (f_pure w _ _)))
  · exact f_self (f_call (f_upd (f_pure w _ _)))
  · show Follows w (startDocument w) p _ _ _; unfold startDocument; refine f_self ?_; rw [if_pos h]; exact f_call (f_upd (f_pure w _ _))
  · show Follows w (startDocument w) p _ _ _; unfold startDocument; refine f_self ?_; rw [if_neg h]; exact f_pure w _ _
  · exact f_upd (f_seq (S := []) (pop_ok (by rw [link_stack]; exact h)) (f_pure w _ _))
  · exact f_upd (f_fail (pop_no (by rw [link_stack]; exact h)))
end PyLean.TextLibs.Dom.Pull
